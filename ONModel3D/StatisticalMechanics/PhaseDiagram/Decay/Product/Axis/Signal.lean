module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import MaximalCorrelation.TwoBlock

/-! Two-point functions of a single centered scalar reading, large-charge/tensorhardy.md,
section on axis sums. Everything here uses only the reflection positivity, the
stationarity and the cubic symmetry of the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState
  signedPermutation exists_dist_eq_coord)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}

/-- The covariances of the one-site reading `φ` are the values of `T`. -/
structure IsReading (ν : ProbabilityMeasure (SpinConfiguration N)) (φ : Spin N → ℝ)
    (T : Site → ℝ) : Prop where
  positive : IsReflectionPositiveState ν.toMeasure
  continuous : Continuous φ
  pair : ∀ x y : Site, covariance (fun σ : SpinConfiguration N => φ (σ x))
    (fun σ => φ (σ y)) ν.toMeasure = T (x - y)
  nonneg : ∀ x, 0 ≤ T x

namespace IsReading

theorem reading_continuous (h : IsReading ν φ T) (x : Site) :
    Continuous fun σ : SpinConfiguration N => φ (σ x) :=
  h.continuous.comp (continuous_apply x)

theorem site (h : IsReading ν φ T) (x : Site) :
    IsLocalL2 ν.toMeasure {x} (fun σ : SpinConfiguration N => φ (σ x)) :=
  ⟨(h.reading_continuous x).measurable,
    (h.reading_continuous x).memLp_of_hasCompactSupport (.of_compactSpace _),
    fun _ _ he => congrArg φ (he x rfl)⟩

theorem neg (h : IsReading ν φ T) (x : Site) : T (-x) = T x := by
  have hc := covariance_comm (fun σ : SpinConfiguration N => φ (σ 0))
    (fun σ => φ (σ x)) (μ := ν.toMeasure)
  rwa [h.pair,h.pair,zero_sub,sub_zero] at hc

theorem cubic (h : IsReading ν φ T) (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Site) : T (signedPermutation π ε x) = T x := by
  have hp := h.positive.cubic π ε hε
  have hc := covariance_map (μ := ν.toMeasure)
    (Z := fun σ : SpinConfiguration N => σ ∘ signedPermutation π ε)
    (X := fun σ => φ (σ x)) (Y := fun σ => φ (σ 0))
    (h.reading_continuous x).aestronglyMeasurable (h.reading_continuous 0).aestronglyMeasurable
    hp.aemeasurable
  rw [hp.map_eq,h.pair] at hc
  have he : signedPermutation π ε 0 = 0 := by ext; simp [signedPermutation]
  have hq : T (x - 0) = T (signedPermutation π ε x - signedPermutation π ε 0) :=
    hc.trans (h.pair (signedPermutation π ε x) (signedPermutation π ε 0))
  rw [he,sub_zero,sub_zero] at hq
  exact hq.symm

theorem pair_eq (h : IsReading ν φ T) (n : Normal) (x y : Site) (k : ℤ) (j : ℕ) :
    n.pair ν.toMeasure k (fun σ => φ (σ x)) (fun σ => φ (σ y)) j =
      T (x - n.mirror (k - j) y) := h.pair x (n.mirror (k - j) y)

/-- Reflection Cauchy inequality for a point and the origin on opposite sides. -/
theorem mirror (h : IsReading ν φ T) (n : Normal) (x : Site) {k : ℤ} (hk : 0 ≤ k)
    (hx : k ≤ n.ht x) : T x ^ 2 ≤ T ((n.ht x - k) • n.v) * T (k • n.v) := by
  have h0 : Set.MapsTo (n.mirror k) {(0 : Site)} {z | k ≤ n.ht z} := by
    rintro y (rfl : y = 0)
    change k ≤ n.ht (n.mirror k 0)
    rw [n.ht_mirror,map_zero]
    omega
  have hc := (n.mirror_positive h.positive k).covariance_sq_le_of_opposite
    (n.mirror_preserving h.positive k) (n.mirror_involutive k)
    (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hx)
    (Set.finite_singleton (0 : Site)) h0 (h.site x) (h.site 0)
  have hd (y : Site) : covariance (fun σ : SpinConfiguration N => φ (σ y))
      (fun σ => φ ((σ ∘ n.mirror k) y)) ν.toMeasure = T ((n.ht y - k) • n.v) := by
    rw [show T ((n.ht y - k) • n.v) = T (y - n.mirror k y) by
      rw [Normal.mirror,sub_add_cancel_left,← neg_smul,neg_sub]]
    exact h.pair y (n.mirror k y)
  have he := h.pair x 0
  rw [sub_zero] at he
  simp only [hd,he] at hc
  rwa [map_zero,zero_sub,neg_smul,h.neg] at hc

theorem smul_axis (h : IsReading ν φ T) (i : Fin 3) (m : ℤ) :
    T (m • (Normal.axis i).v) = T (axis m.natAbs) := by
  have hs : signedPermutation (Equiv.swap 0 i) 1 (Pi.single i m) = Pi.single 0 m := by
    funext j
    simp only [signedPermutation,Pi.one_apply,one_mul]
    by_cases hj : j = 0
    · simp [hj]
    · have hi : Equiv.swap 0 i j ≠ i := fun he => hj (by
        simpa using congrArg (Equiv.swap 0 i) he)
      simp [hj,hi]
  have hm : m • (Normal.axis i).v = Pi.single i m := by
    rw [Normal.axis_v,← Pi.single_smul]
    simp
  rw [hm,← h.cubic (Equiv.swap 0 i) 1 (fun _ => .inl rfl),hs]
  rcases Int.natAbs_eq m with he | he
  · rw [axis,← he]
  · conv_lhs => rw [he,Pi.single_neg,h.neg]
    rfl

theorem antitone (h : IsReading ν φ T) : Antitone fun r => T (axis r) := by
  have hp := (Normal.axis 0).pair_antitone h.positive (k := 0)
    (Set.finite_singleton (0 : Site))
    (Set.singleton_subset_iff.mpr (show (0 : ℤ) ≤ (Normal.axis 0).ht 0 by simp)) (h.site 0)
  intro r s hrs
  have he := hp hrs
  simp only [h.pair_eq] at he
  have hz (j : ℕ) : T ((0 : Site) - (Normal.axis 0).mirror (0 - j) 0) = T (axis j) := by
    rw [Normal.mirror,map_zero,sub_zero,zero_sub,zero_add,zero_sub,neg_smul,neg_neg,h.smul_axis]
    rfl
  simpa only [hz] using he

theorem logConvex (h : IsReading ν φ T) {a b s : ℕ} (hs : a + b = 2 * s) :
    T (axis s) ^ 2 ≤ T (axis a) * T (axis b) := by
  have hv : (Normal.axis 0).ht (axis s) = 2 * (s : ℤ) := by simp [axis]
  have hm := h.mirror (Normal.axis 0) (axis s) (Int.natCast_nonneg b) (by rw [hv]; omega)
  rw [hv,show 2 * (s : ℤ) - b = a by omega,h.smul_axis,h.smul_axis] at hm
  exact hm

theorem le_coord (h : IsReading ν φ T) (x : Site) (i : Fin 3) :
    T x ≤ T (axis (x i).natAbs) := by
  have ha (y : Site) (hy : 0 ≤ y i) : T y ≤ T (axis (y i).natAbs) := by
    have hm := h.mirror (Normal.axis i) y hy (by rw [Normal.axis_ht]; omega)
    rw [Normal.axis_ht,show 2 * y i - y i = y i by ring,h.smul_axis,← sq] at hm
    exact le_of_sq_le_sq hm (h.nonneg _)
  rcases le_total 0 (x i) with hx | hx
  · exact ha x hx
  · have hy := ha (-x) (neg_nonneg.mpr hx)
    rwa [h.neg,Pi.neg_apply,Int.natAbs_neg] at hy

/-- The value at any site is at most the axial value at its maximum norm. -/
theorem le_axis (h : IsReading ν φ T) {x : Site} {r : ℕ} (hx : (r : ℝ) ≤ ‖x‖) :
    T x ≤ T (axis r) := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x 0
  simp only [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero] at hi
  rw [hi] at hx
  have ht : (r : ℤ) ≤ |x i| := by exact_mod_cast hx
  rw [← Int.natCast_natAbs] at ht
  exact (h.le_coord x i).trans (h.antitone (Int.ofNat_le.mp ht))

theorem smul_le (h : IsReading ν φ T) (n : Normal) {m : ℤ} {b : ℕ} (hm : (b : ℤ) ≤ m) :
    T (m • n.v) ≤ T (axis b) := by
  apply h.le_axis
  rw [← dist_zero_right,n.dist_zsmul_v]
  exact (by exact_mod_cast hm : (b : ℝ) ≤ m).trans (le_abs_self _)

end IsReading
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
end
