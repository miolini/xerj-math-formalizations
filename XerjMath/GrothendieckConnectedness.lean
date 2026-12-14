module

public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Nilpotent.Lemmas

@[expose] public section

/-!
# Grothendieck's Connectedness Theorem (Depth-2 Connectedness)

This file formalizes Grothendieck's connectedness theorem (Hartshorne's depth-2
connectedness criterion) for a local ring `(R, 𝔪)` admitting an `R`-regular
sequence `(x, y)` of length `2` in `𝔪`:

1. `grothendieck_connectedness_ideals`: If `I, J : Ideal R` satisfy
   `I ⊓ J ≤ nilradical R` and `IsLocalRing.maximalIdeal R ≤ (I ⊔ J).radical`,
   then `I ≤ nilradical R ∨ J ≤ nilradical R`.
2. `grothendieck_connectedness_punctured_spectrum`: The punctured spectrum
   `{ p : PrimeSpectrum R | p.asIdeal ≠ IsLocalRing.maximalIdeal R }` is
   preconnected (and connected when `R` is nontrivial).
-/

namespace GrothendieckConnectedness

section RegularSeqHelpers

variable {R : Type*} [CommRing R]

theorem isSMulRegular_pow {x : R} (hx : IsSMulRegular R x) (n : ℕ) :
    IsSMulRegular R (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro a b h
    simpa using h
  | succ n ih =>
    rw [pow_succ']
    intro a b h
    exact ih (hx (by simpa [mul_smul, mul_assoc] using h))

private theorem isSMulRegular_quot_iff {I : Ideal R} {r : R} :
    IsSMulRegular (R ⧸ I) r ↔ ∀ z : R, r * z ∈ I → z ∈ I := by
  constructor
  · intro h z hz
    have h0 : r • (Ideal.Quotient.mk I z) = r • (Ideal.Quotient.mk I 0) := by
      change Ideal.Quotient.mk I (r * z) = Ideal.Quotient.mk I (r * 0)
      rw [mul_zero, Ideal.Quotient.eq]
      simpa using hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h h0)
  · intro h a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk I (r * a) = Ideal.Quotient.mk I (r * b) at hab
    rw [Ideal.Quotient.eq, ← mul_sub] at hab
    rw [Ideal.Quotient.eq]
    exact h (a - b) hab

theorem isSMulRegular_quot_span_pow_left {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (m : ℕ) :
    IsSMulRegular (R ⧸ Ideal.span {x ^ m}) y := by
  rw [isSMulRegular_quot_iff]
  induction m with
  | zero =>
    intro z _
    rw [pow_zero, Ideal.span_singleton_one]
    trivial
  | succ m ih =>
    intro z hz
    rw [Ideal.mem_span_singleton] at hz ⊢
    obtain ⟨c, hc⟩ := hz
    have hz1 : y * z ∈ Ideal.span {x} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨c * x ^ m, by rw [hc, pow_succ']; ring⟩
    have hz_mem : z ∈ Ideal.span {x} :=
      (isSMulRegular_quot_iff.mp hy) z hz1
    rw [Ideal.mem_span_singleton] at hz_mem
    obtain ⟨z', rfl⟩ := hz_mem
    have hmul : x * (y * z') = x * (c * x ^ m) := by
      calc
        x * (y * z') = y * (x * z') := by ring
        _ = x ^ (m + 1) * c := hc
        _ = x * (c * x ^ m) := by rw [pow_succ']; ring
    have hyz' : y * z' ∈ Ideal.span {x ^ m} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨c, hx (by simpa [smul_eq_mul, mul_comm (x ^ m) c] using hmul)⟩
    have hz'_mem : z' ∈ Ideal.span {x ^ m} := ih z' hyz'
    rw [Ideal.mem_span_singleton] at hz'_mem
    obtain ⟨d, rfl⟩ := hz'_mem
    exact ⟨d, by rw [pow_succ']; ring⟩

theorem isSMulRegular_quot_span_pow {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (m n : ℕ) :
    IsSMulRegular (R ⧸ Ideal.span {x ^ m}) (y ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro a b h
    simpa using h
  | succ n ih =>
    rw [pow_succ']
    intro a b h
    have h1 : IsSMulRegular (R ⧸ Ideal.span {x ^ m}) y :=
      isSMulRegular_quot_span_pow_left hx hy m
    exact ih (h1 (by simpa [mul_smul] using h))

end RegularSeqHelpers

section IdempotentHelpers

private theorem isIdempotentElem_lift_of_add_eq_one {A : Type*} [CommRing A]
    {u v : A} (huv : u + v = 1) {k : ℕ} (hk : (u * v) ^ k = 0) :
    ∃ e : A, e * e = e ∧ e ∈ Ideal.span {u} ∧ 1 - e ∈ Ideal.span {v} := by
  let f : ℕ → A := fun i => (Nat.choose (2 * k + 1) i : A) * u ^ i * v ^ (2 * k + 1 - i)
  let e : A := ∑ i ∈ Finset.Ico (k + 1) (2 * k + 2), f i
  have hsum : (∑ i ∈ Finset.range (k + 1), f i) + e = 1 := by
    have h1 : (u + v) ^ (2 * k + 1) = ∑ i ∈ Finset.range (2 * k + 2), f i := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f]
      ring
    rw [huv, one_pow] at h1
    rw [h1]
    exact Finset.sum_range_add_sum_Ico f (by omega : k + 1 ≤ 2 * k + 2)
  have he_sub : 1 - e = ∑ i ∈ Finset.range (k + 1), f i := by
    rw [← hsum]; ring
  have he_u : e ∈ Ideal.span {u ^ k} := by
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ i)
    rw [Ideal.mem_span_singleton]
    refine ⟨(Nat.choose (2 * k + 1) i : A) * u ^ m * v ^ (2 * k + 1 - i), ?_⟩
    dsimp [f]
    rw [hm, pow_add]
    ring
  have h1e_v : 1 - e ∈ Ideal.span {v ^ k} := by
    rw [he_sub]
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ 2 * k + 1 - i)
    rw [Ideal.mem_span_singleton]
    refine ⟨(Nat.choose (2 * k + 1) i : A) * u ^ i * v ^ m, ?_⟩
    dsimp [f]
    rw [hm, pow_add]
    ring
  have he_mul : e * (1 - e) = 0 := by
    rw [Ideal.mem_span_singleton] at he_u h1e_v
    obtain ⟨p, hp⟩ := he_u
    obtain ⟨q, hq⟩ := h1e_v
    calc
      e * (1 - e) = (u ^ k * p) * (1 - e) := by conv_lhs => lhs; rw [hp]
      _ = (u ^ k * p) * (v ^ k * q) := by rw [hq]
      _ = (u * v) ^ k * (p * q) := by rw [mul_pow]; ring
      _ = 0 := by rw [hk, zero_mul]
  have he_idem : e * e = e := by
    calc
      e * e = e - e * (1 - e) := by ring
      _ = e := by rw [he_mul, sub_zero]
  have he_ideal_u : e ∈ Ideal.span {u} := by
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ i)
    rw [Ideal.mem_span_singleton]
    refine ⟨(Nat.choose (2 * k + 1) i : A) * u ^ m * v ^ (2 * k + 1 - i), ?_⟩
    dsimp [f]
    rw [hm, pow_add, pow_one]
    ring
  have h1e_ideal_v : 1 - e ∈ Ideal.span {v} := by
    rw [he_sub]
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ 2 * k + 1 - i)
    rw [Ideal.mem_span_singleton]
    refine ⟨(Nat.choose (2 * k + 1) i : A) * u ^ i * v ^ m, ?_⟩
    dsimp [f]
    rw [hm, pow_add, pow_one]
    ring
  exact ⟨e, he_idem, he_ideal_u, h1e_ideal_v⟩

private theorem eq_of_isIdempotentElem_of_sub_mem_nilradical {A : Type*} [CommRing A]
    {e₁ e₂ : A} (h1 : e₁ * e₁ = e₁) (h2 : e₂ * e₂ = e₂)
    (hdiff : e₁ - e₂ ∈ nilradical A) : e₁ = e₂ := by
  have hcube : (e₁ - e₂) ^ 3 = e₁ - e₂ := by
    calc
      (e₁ - e₂) ^ 3 = e₁ * (e₁ * e₁) - 3 * (e₁ * e₁) * e₂ + 3 * e₁ * (e₂ * e₂) - e₂ * (e₂ * e₂) := by ring
      _ = e₁ - 3 * e₁ * e₂ + 3 * e₁ * e₂ - e₂ := by rw [h1, h2, h1, h2]
      _ = e₁ - e₂ := by ring
  have hodd : ∀ m : ℕ, (e₁ - e₂) ^ (2 * m + 1) = e₁ - e₂ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        (e₁ - e₂) ^ (2 * (m + 1) + 1) = (e₁ - e₂) ^ (2 * m + 1) * (e₁ - e₂) ^ 2 := by ring
        _ = (e₁ - e₂) ^ 3 := by rw [ih]; ring
        _ = e₁ - e₂ := hcube
  obtain ⟨m, hm⟩ := hdiff
  have hzero : (e₁ - e₂) ^ (2 * m + 1) = 0 := by
    calc
      (e₁ - e₂) ^ (2 * m + 1) = (e₁ - e₂) ^ m * (e₁ - e₂) ^ (m + 1) := by ring
      _ = 0 := by rw [hm, zero_mul]
  rw [hodd m] at hzero
  exact sub_eq_zero.mp hzero

end IdempotentHelpers

section MainTheorems

variable {R : Type*} [CommRing R] [IsLocalRing R]

omit [IsLocalRing R] in
private theorem mayer_vietoris_regular_seq {X Y : R}
    (hX : IsSMulRegular R X) (hY : IsSMulRegular (R ⧸ Ideal.span {X}) Y)
    (eX : Localization.Away X) (eY : Localization.Away Y)
    (hagree :
      IsLocalization.Away.lift (S := Localization.Away X) X
          (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (X * Y)) (X * Y)
            (dvd_mul_right X Y)) eX =
        IsLocalization.Away.lift (S := Localization.Away Y) Y
          (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (X * Y)) (X * Y)
            (dvd_mul_left Y X)) eY) :
    ∃ w : R,
      algebraMap R (Localization.Away X) w = eX ∧
      algebraMap R (Localization.Away Y) w = eY := by
  obtain ⟨⟨u, ⟨_, p, rfl⟩⟩, hu⟩ := IsLocalization.mk'_surjective (Submonoid.powers X) eX
  obtain ⟨⟨v, ⟨_, q, rfl⟩⟩, hv⟩ := IsLocalization.mk'_surjective (Submonoid.powers Y) eY
  subst hu hv
  set φXY := algebraMap R (Localization.Away (X * Y))
  set πX := IsLocalization.Away.lift (S := Localization.Away X) X
    (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (X * Y)) (X * Y)
      (dvd_mul_right X Y))
  set πY := IsLocalization.Away.lift (S := Localization.Away Y) Y
    (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (X * Y)) (X * Y)
      (dvd_mul_left Y X))
  have hπX_mk : πX (IsLocalization.mk' (Localization.Away X) u (⟨X ^ p, p, rfl⟩ : Submonoid.powers X)) *
      φXY (X ^ p) = φXY u := by
    calc
      πX (IsLocalization.mk' (Localization.Away X) u (⟨X ^ p, p, rfl⟩ : Submonoid.powers X)) *
          φXY (X ^ p) =
        πX (IsLocalization.mk' (Localization.Away X) u (⟨X ^ p, p, rfl⟩ : Submonoid.powers X)) *
          πX (algebraMap R (Localization.Away X) (X ^ p)) := by
            rw [IsLocalization.Away.lift_eq]
      _ = πX (IsLocalization.mk' (Localization.Away X) u (⟨X ^ p, p, rfl⟩ : Submonoid.powers X) *
          algebraMap R (Localization.Away X) (X ^ p)) := (map_mul _ _ _).symm
      _ = πX (algebraMap R (Localization.Away X) u) := by
            rw [IsLocalization.mk'_spec]
      _ = φXY u := IsLocalization.Away.lift_eq _ _ u
  have hπY_mk : πY (IsLocalization.mk' (Localization.Away Y) v (⟨Y ^ q, q, rfl⟩ : Submonoid.powers Y)) *
      φXY (Y ^ q) = φXY v := by
    calc
      πY (IsLocalization.mk' (Localization.Away Y) v (⟨Y ^ q, q, rfl⟩ : Submonoid.powers Y)) *
          φXY (Y ^ q) =
        πY (IsLocalization.mk' (Localization.Away Y) v (⟨Y ^ q, q, rfl⟩ : Submonoid.powers Y)) *
          πY (algebraMap R (Localization.Away Y) (Y ^ q)) := by
            rw [IsLocalization.Away.lift_eq]
      _ = πY (IsLocalization.mk' (Localization.Away Y) v (⟨Y ^ q, q, rfl⟩ : Submonoid.powers Y) *
          algebraMap R (Localization.Away Y) (Y ^ q)) := (map_mul _ _ _).symm
      _ = πY (algebraMap R (Localization.Away Y) v) := by
            rw [IsLocalization.mk'_spec]
      _ = φXY v := IsLocalization.Away.lift_eq _ _ v
  have heq_XY : φXY (u * Y ^ q) = φXY (v * X ^ p) := by
    rw [map_mul, map_mul, ← hπX_mk, ← hπY_mk, hagree]
    ring
  rw [IsLocalization.eq_iff_exists (Submonoid.powers (X * Y)) (Localization.Away (X * Y))] at heq_XY
  obtain ⟨⟨_, r, rfl⟩, hr⟩ := heq_XY
  have hr0 : (X * Y) ^ r * (u * Y ^ q - v * X ^ p) = 0 := by
    simpa [sub_eq_zero, mul_sub] using hr
  have hr1 : X ^ r * (Y ^ r * (u * Y ^ q - v * X ^ p)) = 0 := by
    calc
      X ^ r * (Y ^ r * (u * Y ^ q - v * X ^ p)) = (X * Y) ^ r * (u * Y ^ q - v * X ^ p) := by
        rw [mul_pow]; ring
      _ = 0 := hr0
  have hr2 : Y ^ r * (u * Y ^ q - v * X ^ p) = 0 := by
    have hXr : IsSMulRegular R (X ^ r) := isSMulRegular_pow hX r
    exact hXr (by simpa [smul_eq_mul] using hr1)
  have hu_mem : u * Y ^ (q + r) ∈ Ideal.span {X ^ p} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨v * Y ^ r, ?_⟩
    have h2' : u * Y ^ (q + r) - v * X ^ p * Y ^ r = 0 := by
      calc
        u * Y ^ (q + r) - v * X ^ p * Y ^ r = Y ^ r * (u * Y ^ q - v * X ^ p) := by
          rw [pow_add]; ring
        _ = 0 := hr2
    linear_combination h2'
  have hY_reg : IsSMulRegular (R ⧸ Ideal.span {X ^ p}) (Y ^ (q + r)) :=
    isSMulRegular_quot_span_pow hX hY p (q + r)
  have hu_span : u ∈ Ideal.span {X ^ p} :=
    (isSMulRegular_quot_iff.mp hY_reg) u (by simpa [mul_comm] using hu_mem)
  rw [Ideal.mem_span_singleton] at hu_span
  obtain ⟨w, rfl⟩ := hu_span
  have hwX : algebraMap R (Localization.Away X) w =
      IsLocalization.mk' (Localization.Away X) (X ^ p * w) (⟨X ^ p, p, rfl⟩ : Submonoid.powers X) := by
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    simp [map_mul, mul_comm]
  refine ⟨w, hwX, ?_⟩
  have hw_eq_v : φXY (w * Y ^ q) = φXY v := by
    have h1 : φXY (X ^ p) * φXY (w * Y ^ q) = φXY (X ^ p) * φXY v := by
      calc
        φXY (X ^ p) * φXY (w * Y ^ q) = φXY (X ^ p * w) * φXY (Y ^ q) := by
          simp [map_mul, mul_assoc]
        _ = πX (IsLocalization.mk' (Localization.Away X) (X ^ p * w)
              (⟨X ^ p, p, rfl⟩ : Submonoid.powers X)) * φXY (X ^ p) * φXY (Y ^ q) := by
          rw [hπX_mk]
        _ = πY (IsLocalization.mk' (Localization.Away Y) v
              (⟨Y ^ q, q, rfl⟩ : Submonoid.powers Y)) * φXY (X ^ p) * φXY (Y ^ q) := by
          rw [hagree]
        _ = φXY v * φXY (X ^ p) := by
          rw [mul_right_comm, hπY_mk]
        _ = φXY (X ^ p) * φXY v := mul_comm _ _
    exact (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (X * Y)) (X * Y)
      (dvd_mul_right X Y) |>.pow p).mul_left_cancel (by simpa [φXY] using h1)
  rw [IsLocalization.eq_iff_exists (Submonoid.powers (X * Y)) (Localization.Away (X * Y))] at hw_eq_v
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := hw_eq_v
  have hs0 : X ^ s * (Y ^ s * (w * Y ^ q - v)) = 0 := by
    have hs' : (X * Y) ^ s * (w * Y ^ q - v) = 0 := by simpa [sub_eq_zero, mul_sub] using hs
    calc
      X ^ s * (Y ^ s * (w * Y ^ q - v)) = (X * Y) ^ s * (w * Y ^ q - v) := by
        rw [mul_pow]; ring
      _ = 0 := hs'
  have hs1 : Y ^ s * (w * Y ^ q - v) = 0 :=
    (isSMulRegular_pow hX s) (by simpa [smul_eq_mul] using hs0)
  symm
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
  rw [IsLocalization.eq_iff_exists (Submonoid.powers Y) (Localization.Away Y)]
  refine ⟨⟨Y ^ s, s, rfl⟩, ?_⟩
  have hs1' : Y ^ s * v = Y ^ s * (w * Y ^ q) := by linear_combination -hs1
  simpa using hs1'

omit [IsLocalRing R] in
private theorem away_injective_of_isSMulRegular {X : R} (hX : IsSMulRegular R X) :
    Function.Injective (algebraMap R (Localization.Away X)) := by
  intro a b hab
  rw [IsLocalization.eq_iff_exists (Submonoid.powers X) (Localization.Away X)] at hab
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hab
  have h0 : X ^ n * (a - b) = 0 := by simpa [sub_eq_zero, mul_sub] using hn
  exact sub_eq_zero.mp ((isSMulRegular_pow hX n) (by simpa [smul_eq_mul] using h0))

private theorem isLocalRing_idem_eq_zero_or_one {w : R} (hw : w * w = w) :
    w = 0 ∨ w = 1 := by
  have hmul : w * (1 - w) = 0 := by linear_combination -hw
  by_cases hw_unit : IsUnit w
  · right
    have h1w : 1 - w = 0 := hw_unit.mul_right_eq_zero.mp hmul
    exact (sub_eq_zero.mp h1w).symm
  · left
    have h1w_unit : IsUnit (1 - w) := by
      rw [← IsLocalRing.notMem_maximalIdeal] at hw_unit ⊢
      have hw_mem : w ∈ IsLocalRing.maximalIdeal R := not_not.mp hw_unit
      intro hmem
      have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        have := Ideal.add_mem _ hw_mem hmem
        simp at this
      exact (IsLocalRing.maximalIdeal.isMaximal (R := R)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact h1w_unit.mul_left_eq_zero.mp hmul

/-- **Grothendieck's connectedness theorem (ideal-theoretic form)**:
For a local ring `(R, 𝔪)` admitting an `R`-regular sequence `(x, y)` in `𝔪`,
if two ideals `I, J : Ideal R` satisfy `I ⊓ J ≤ nilradical R` and `𝔪 ≤ (I ⊔ J).radical`,
then `I ≤ nilradical R ∨ J ≤ nilradical R`. -/
theorem grothendieck_connectedness_ideals {x y : R}
    (hx : IsSMulRegular R x) (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y)
    (hx_mem : x ∈ IsLocalRing.maximalIdeal R) (hy_mem : y ∈ IsLocalRing.maximalIdeal R)
    {I J : Ideal R} (hIJ : I ⊓ J ≤ nilradical R)
    (hsum : IsLocalRing.maximalIdeal R ≤ (I ⊔ J).radical) :
    I ≤ nilradical R ∨ J ≤ nilradical R := by
  obtain ⟨m, hm⟩ := hsum hx_mem
  obtain ⟨n, hn⟩ := hsum hy_mem
  set X : R := x ^ m
  set Y : R := y ^ n
  have hX : IsSMulRegular R X := isSMulRegular_pow hx m
  have hY : IsSMulRegular (R ⧸ Ideal.span {X}) Y := isSMulRegular_quot_span_pow hx hy m n
  rw [Submodule.mem_sup] at hm hn
  obtain ⟨a, ha, b, hb, hab⟩ := hm
  obtain ⟨c, hc, d, hd, hcd⟩ := hn
  set φX := algebraMap R (Localization.Away X)
  set φY := algebraMap R (Localization.Away Y)
  set φXY := algebraMap R (Localization.Away (X * Y))
  let invX : Localization.Away X :=
    ↑(IsLocalization.Away.algebraMap_isUnit (S := Localization.Away X) X).unit⁻¹
  let invY : Localization.Away Y :=
    ↑(IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Y) Y).unit⁻¹
  have hX_invX : φX X * invX = 1 :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away X) X).mul_val_inv
  have hY_invY : φY Y * invY = 1 :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Y) Y).mul_val_inv
  have huvX : φX a * invX + φX b * invX = 1 := by
    rw [← add_mul, ← map_add, hab, hX_invX]
  have huvY : φY c * invY + φY d * invY = 1 := by
    rw [← add_mul, ← map_add, hcd, hY_invY]
  have hab_nil : a * b ∈ nilradical R := hIJ ⟨Ideal.mul_mem_right b I ha, Ideal.mul_mem_left J a hb⟩
  have hcd_nil : c * d ∈ nilradical R := hIJ ⟨Ideal.mul_mem_right d I hc, Ideal.mul_mem_left J c hd⟩
  obtain ⟨kX, hkX⟩ := hab_nil
  obtain ⟨kY, hkY⟩ := hcd_nil
  have hmulX : ((φX a * invX) * (φX b * invX)) ^ kX = 0 := by
    calc
      ((φX a * invX) * (φX b * invX)) ^ kX = φX ((a * b) ^ kX) * invX ^ (2 * kX) := by
        rw [map_pow, map_mul]; ring
      _ = 0 := by rw [hkX, map_zero, zero_mul]
  have hmulY : ((φY c * invY) * (φY d * invY)) ^ kY = 0 := by
    calc
      ((φY c * invY) * (φY d * invY)) ^ kY = φY ((c * d) ^ kY) * invY ^ (2 * kY) := by
        rw [map_pow, map_mul]; ring
      _ = 0 := by rw [hkY, map_zero, zero_mul]
  obtain ⟨eX, heX_idem, heX_u, h1eX_v⟩ := isIdempotentElem_lift_of_add_eq_one huvX hmulX
  obtain ⟨eY, heY_idem, heY_u, h1eY_v⟩ := isIdempotentElem_lift_of_add_eq_one huvY hmulY
  set πX := IsLocalization.Away.lift (S := Localization.Away X) X
    (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (X * Y)) (X * Y)
      (dvd_mul_right X Y))
  set πY := IsLocalization.Away.lift (S := Localization.Away Y) Y
    (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (X * Y)) (X * Y)
      (dvd_mul_left Y X))
  have hπX_idem : πX eX * πX eX = πX eX := by rw [← map_mul, heX_idem]
  have hπY_idem : πY eY * πY eY = πY eY := by rw [← map_mul, heY_idem]
  have hdiff_nil : πX eX - πY eY ∈ nilradical (Localization.Away (X * Y)) := by
    rw [Ideal.mem_span_singleton] at heX_u h1eX_v heY_u h1eY_v
    obtain ⟨pX, hpX⟩ := heX_u
    obtain ⟨qX, hqX⟩ := h1eX_v
    obtain ⟨pY, hpY⟩ := heY_u
    obtain ⟨qY, hqY⟩ := h1eY_v
    have h1 : πX eX * (1 - πY eY) =
        (πX (invX * pX) * πY (invY * qY)) * φXY (a * d) := by
      have hsubY : 1 - πY eY = πY (1 - eY) := by rw [map_sub, map_one]
      rw [hsubY, hpX, hqY]
      simp only [map_mul, φX, φY, φXY, πX, πY, IsLocalization.Away.lift_eq]
      ring
    have h2 : (1 - πX eX) * πY eY =
        (πX (invX * qX) * πY (invY * pY)) * φXY (b * c) := by
      have hsubX : 1 - πX eX = πX (1 - eX) := by rw [map_sub, map_one]
      rw [hsubX, hqX, hpY]
      simp only [map_mul, φX, φY, φXY, πX, πY, IsLocalization.Away.lift_eq]
      ring
    have had : IsNilpotent (a * d) :=
      hIJ ⟨Ideal.mul_mem_right d I ha, Ideal.mul_mem_left J a hd⟩
    have hbc : IsNilpotent (b * c) :=
      hIJ ⟨Ideal.mul_mem_left I b hc, Ideal.mul_mem_right c J hb⟩
    have had_nil : IsNilpotent (φXY (a * d)) := had.map φXY
    have hbc_nil : IsNilpotent (φXY (b * c)) := hbc.map φXY
    have hnil1 : IsNilpotent (πX eX * (1 - πY eY)) := by
      rw [h1]; exact Commute.isNilpotent_mul_left (Commute.all _ _) had_nil
    have hnil2 : IsNilpotent ((1 - πX eX) * πY eY) := by
      rw [h2]; exact Commute.isNilpotent_mul_left (Commute.all _ _) hbc_nil
    have hsub_eq : πX eX - πY eY = πX eX * (1 - πY eY) - (1 - πX eX) * πY eY := by ring
    rw [hsub_eq]
    exact Commute.isNilpotent_sub (Commute.all _ _) hnil1 hnil2
  have hagree : πX eX = πY eY :=
    eq_of_isIdempotentElem_of_sub_mem_nilradical hπX_idem hπY_idem hdiff_nil
  obtain ⟨w, hwX, hwY⟩ := mayer_vietoris_regular_seq hX hY eX eY hagree
  have hw_idem : w * w = w := by
    apply away_injective_of_isSMulRegular hX
    rw [map_mul, hwX, heX_idem]
  rcases isLocalRing_idem_eq_zero_or_one hw_idem with rfl | rfl
  · left
    rw [map_zero] at hwX
    rw [Ideal.mem_span_singleton] at h1eX_v
    obtain ⟨qX, hqX⟩ := h1eX_v
    rw [← hwX, sub_zero] at hqX
    have hq_eq : 1 = φX b * (invX * qX) := by rw [hqX]; ring
    obtain ⟨⟨t, ⟨_, N, rfl⟩⟩, ht⟩ := IsLocalization.mk'_surjective (Submonoid.powers X) (invX * qX)
    have h1_eq : φX (X ^ N) = φX (b * t) := by
      calc
        φX (X ^ N) = 1 * φX (X ^ N) := (one_mul _).symm
        _ = φX b * (invX * qX * φX (X ^ N)) := by rw [hq_eq]; ring
        _ = φX b * φX t := by
          rw [← ht, IsLocalization.mk'_spec (Localization.Away X) t (⟨X ^ N, N, rfl⟩ : Submonoid.powers X)]
        _ = φX (b * t) := (map_mul _ _ _).symm
    have hXN_J : X ^ N ∈ J := by
      have h_eq := away_injective_of_isSMulRegular hX h1_eq
      rw [h_eq]
      exact Ideal.mul_mem_right t J hb
    intro z hz
    have hzX : z * X ^ N ∈ nilradical R := hIJ ⟨Ideal.mul_mem_right _ I hz, Ideal.mul_mem_left J z hXN_J⟩
    obtain ⟨L, hL⟩ := hzX
    have hXL : X ^ (N * L) * z ^ L = 0 := by
      calc
        X ^ (N * L) * z ^ L = (z * X ^ N) ^ L := by rw [mul_pow, pow_mul]; ring
        _ = 0 := hL
    exact ⟨L, (isSMulRegular_pow hX (N * L)) (by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_zero]; exact hXL)⟩
  · right
    rw [map_one] at hwX
    rw [Ideal.mem_span_singleton] at heX_u
    obtain ⟨pX, hpX⟩ := heX_u
    rw [← hwX] at hpX
    have hp_eq : 1 = φX a * (invX * pX) := by rw [hpX]; ring
    obtain ⟨⟨t, ⟨_, N, rfl⟩⟩, ht⟩ := IsLocalization.mk'_surjective (Submonoid.powers X) (invX * pX)
    have h1_eq : φX (X ^ N) = φX (a * t) := by
      calc
        φX (X ^ N) = 1 * φX (X ^ N) := (one_mul _).symm
        _ = φX a * (invX * pX * φX (X ^ N)) := by rw [hp_eq]; ring
        _ = φX a * φX t := by
          rw [← ht, IsLocalization.mk'_spec (Localization.Away X) t (⟨X ^ N, N, rfl⟩ : Submonoid.powers X)]
        _ = φX (a * t) := (map_mul _ _ _).symm
    have hXN_I : X ^ N ∈ I := by
      have h_eq := away_injective_of_isSMulRegular hX h1_eq
      rw [h_eq]
      exact Ideal.mul_mem_right t I ha
    intro z hz
    have hzX : X ^ N * z ∈ nilradical R := hIJ ⟨Ideal.mul_mem_right z I hXN_I, Ideal.mul_mem_left J _ hz⟩
    obtain ⟨L, hL⟩ := hzX
    have hXL : X ^ (N * L) * z ^ L = 0 := by
      calc
        X ^ (N * L) * z ^ L = (X ^ N * z) ^ L := by rw [mul_pow, pow_mul]
        _ = 0 := hL
    exact ⟨L, (isSMulRegular_pow hX (N * L)) (by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_zero]; exact hXL)⟩

/-- **Grothendieck's connectedness theorem (topological form)**:
For a local ring `(R, 𝔪)` admitting an `R`-regular sequence `(x, y)` in `𝔪`,
the punctured spectrum `Spec(R) \ {𝔪}` is preconnected. -/
theorem grothendieck_connectedness_punctured_spectrum {x y : R}
    (hx : IsSMulRegular R x) (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y)
    (hx_mem : x ∈ IsLocalRing.maximalIdeal R) (hy_mem : y ∈ IsLocalRing.maximalIdeal R) :
    IsPreconnected { p : PrimeSpectrum R | p.asIdeal ≠ IsLocalRing.maximalIdeal R } := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro F₁ F₂ hF₁ hF₂ hU_sub hdisj
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal F₁).mp hF₁
  obtain ⟨J, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal F₂).mp hF₂
  by_cases hI_top : I = ⊤
  · right
    intro p hp
    rcases hU_sub hp with hpI | hpJ
    · exfalso
      rw [hI_top, PrimeSpectrum.mem_zeroLocus] at hpI
      exact p.isPrime.ne_top (top_le_iff.mp hpI)
    · exact hpJ
  by_cases hJ_top : J = ⊤
  · left
    intro p hp
    rcases hU_sub hp with hpI | hpJ
    · exact hpI
    · exfalso
      rw [hJ_top, PrimeSpectrum.mem_zeroLocus] at hpJ
      exact p.isPrime.ne_top (top_le_iff.mp hpJ)
  have hI_le : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI_top
  have hJ_le : J ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hJ_top
  have hIJ : I ⊓ J ≤ nilradical R := by
    rw [nilradical_eq_sInf]
    refine le_sInf fun P hP => ?_
    let p : PrimeSpectrum R := ⟨P, hP⟩
    have hp : p ∈ PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal R) : Set R) := by
      rw [PrimeSpectrum.zeroLocus_inf]
      by_cases hpm : P = IsLocalRing.maximalIdeal R
      · left
        rw [PrimeSpectrum.mem_zeroLocus]
        change I ≤ P
        rw [hpm]
        exact hI_le
      · exact hU_sub hpm
    exact (PrimeSpectrum.mem_zeroLocus _ _).mp hp
  have hsum : IsLocalRing.maximalIdeal R ≤ (I ⊔ J).radical := by
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      ← PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal]
    intro p hp
    rw [PrimeSpectrum.zeroLocus_sup] at hp
    rw [PrimeSpectrum.mem_zeroLocus]
    by_contra hp_ne
    have hmem : p ∈ { q : PrimeSpectrum R | q.asIdeal ≠ IsLocalRing.maximalIdeal R } ∩
        (PrimeSpectrum.zeroLocus (I : Set R) ∩ PrimeSpectrum.zeroLocus (J : Set R)) :=
      ⟨fun h => hp_ne (h ▸ le_rfl), hp⟩
    rw [hdisj] at hmem
    exact hmem
  rcases grothendieck_connectedness_ideals hx hy hx_mem hy_mem hIJ hsum with hI_nil | hJ_nil
  · left
    intro p _
    rw [PrimeSpectrum.mem_zeroLocus]
    exact le_trans hI_nil (nilradical_le_prime p.asIdeal)
  · right
    intro p _
    rw [PrimeSpectrum.mem_zeroLocus]
    exact le_trans hJ_nil (nilradical_le_prime p.asIdeal)

end MainTheorems

end GrothendieckConnectedness
