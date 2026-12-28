module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Orbit
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Integrated defect of real graphs

The graph value is a supremum of affine functions on the positive
parameter axis. Its finiteness gives continuity even for a degenerate
real subspace. The integrated positive difference is allowed to be
infinite, so zero has its literal meaning.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm ClosedSubmodule Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : ClosedSubmodule ℝ H} {L : ClosedSubmodule ℝ E} {V : H →ₗᵢ[ℂ] E}
    {t : ℝ} {x : H}

def value (K : ClosedSubmodule ℝ H) (x : H) (t : ℝ) : ℝ :=
  ⨆ p : {p : H × H // Relation K p.1 p.2}, trial x t p.val.1 p.val.2

theorem trial_bound (x a b : H) (ht : 0 < t) : trial x t a b ≤ ‖x‖ ^ 2 / t := by
  rw [trial, le_div_iff₀ ht]
  nlinarith only [sq_nonneg (‖x‖ - t * ‖a‖),
    mul_le_mul_of_nonneg_left (real_inner_le_norm x a) ht.le, mul_nonneg ht.le (sq_nonneg ‖b‖)]

theorem trial_le (x : H) (ht : 0 < t) {a b : H} (h : Relation K a b) :
    trial x t a b ≤ value K x t := by
  refine le_ciSup (f := fun p : {p : H × H // Relation K p.1 p.2} =>
    trial x t p.val.1 p.val.2) ?_ ⟨(a, b), h⟩
  exact ⟨_, Set.forall_mem_range.mpr fun _ => trial_bound x _ _ ht⟩

theorem value_le {r : ℝ} (h : ∀ a b, Relation K a b → trial x t a b ≤ r) :
    value K x t ≤ r := by
  have : Nonempty {p : H × H // Relation K p.1 p.2} :=
    ⟨⟨(0, 0), by simp [Relation]⟩⟩
  exact ciSup_le fun p => h _ _ p.property

theorem continuousOn_value (K : ClosedSubmodule ℝ H) (x : H) :
    ContinuousOn (value K x) (Ioi 0) := by
  apply ConvexOn.continuousOn isOpen_Ioi
  refine ⟨convex_Ioi _, ?_⟩
  intro s hs t ht a b ha hb hab
  apply value_le
  intro u v huv
  simp only [smul_eq_mul]
  refine Eq.trans_le ?_ (add_le_add (mul_le_mul_of_nonneg_left (trial_le x hs huv) ha)
    (mul_le_mul_of_nonneg_left (trial_le x ht huv) hb))
  unfold trial
  linear_combination (‖v‖ ^ 2 - 2 * ⟪x, u⟫_ℝ) * hab

theorem value_mono (hu : ∀ z ∈ K, V z ∈ L) (x : H) (ht : 0 < t) :
    value K x t ≤ value L (V x) t := by
  refine value_le fun a b h => ?_
  have hm : Relation L (V a) (V b) := by
    refine ⟨by rw [← map_add]; exact hu _ h.1, ?_⟩
    obtain ⟨z, hz, he⟩ := mem_mulI_iff.mp h.2
    rw [← map_sub, he, map_smul]
    exact mulI_mem (hu _ hz)
  simpa only [trial, inner_real_eq_re_inner, V.inner_map_map, V.norm_map] using
    trial_le (V x) ht hm

def defect (V : H →ₗᵢ[ℂ] E) (K : ClosedSubmodule ℝ H) (L : ClosedSubmodule ℝ E)
    (x : H) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (value L (V x) t - value K x t)

theorem defect_zero_iff (hu : ∀ z ∈ K, V z ∈ L) :
    defect V K L x = 0 ↔ ∀ t, 0 < t → value L (V x) t = value K x t := by
  have hc := continuousOn_value L (V x)
  have hc' := continuousOn_value K x
  have hm : AEMeasurable (fun t => ENNReal.ofReal (value L (V x) t - value K x t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((hc.sub hc').aemeasurable measurableSet_Ioi).ennreal_ofReal
  rw [defect, lintegral_eq_zero_iff' hm]
  constructor
  · intro h
    have hv : value L (V x) =ᵐ[volume.restrict (Ioi 0)] value K x := by
      filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with t ht ht'
      exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp ht)) (value_mono hu x ht')
    exact fun _ ht => Measure.eqOn_open_of_ae_eq hv isOpen_Ioi hc hc' ht
  · intro h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [h t ht]

variable [CompleteSpace H]

theorem value_standard (S : StandardSubspace H) (x : H) (ht : 0 < t) :
    value S.toClosedSubmodule x t = resValue S x t := by
  apply le_antisymm
  · refine value_le fun u v huv => ?_
    rw [trial, inner_real_eq_re_inner, resolver_score S x ht u v huv]
    exact sub_le_self _ (add_nonneg (mul_nonneg ht.le (sq_nonneg _)) (sq_nonneg _))
  · let V : H →ₗᵢ[ℂ] H := LinearIsometry.id
    rw [← optimizer V S x ht]
    exact trial_le x ht (K := S.toClosedSubmodule) (transform_graph S (resolver S t x))

theorem defect_eq_entropy [CompleteSpace E] {S : StandardSubspace H} {T : StandardSubspace E}
    (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ T.toClosedSubmodule)
    (hi : IntegrableOn (gap S x) (Ioi 0)) (hj : IntegrableOn (gap T (V x)) (Ioi 0)) :
    defect V S.toClosedSubmodule T.toClosedSubmodule x =
      ENNReal.ofReal (entropy T (V x) - entropy S x) := by
  have he (t : ℝ) (ht : 0 < t) :
      gap T (V x) t - gap S x t =
        value T.toClosedSubmodule (V x) t - value S.toClosedSubmodule x t := by
    rw [gap, gap, value_standard T _ ht, value_standard S _ ht, V.norm_map]
    ring
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => gap T (V x) t - gap S x t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (sub_nonneg.mpr (value_mono hu x ht)).trans_eq (he t ht).symm
  rw [entropy, entropy, ← integral_sub hj hi]
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal (hj.sub hi) hn).symm
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact congrArg ENNReal.ofReal (he t ht).symm

/-- The equality case on a single axis window, without ambient standardness. -/
theorem polar_orbit_of_zero [CompleteSpace E] {S : StandardSubspace H}
    (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ L) (hx : x ∈ S.toClosedSubmodule)
    (hz : defect V S.toClosedSubmodule L x = 0) (s : ℝ) :
    V (polar S (motion S s x)) ∈ L.symplComp := by
  refine polar_orbit hu hx (Eventually.frequently ?_) s
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' := one_pos.trans (show 1 < t from ht)
  intro a b hab
  exact (trial_le _ ht' hab).trans_eq
    (((defect_zero_iff hu).mp hz t ht').trans (value_standard S x ht'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis
end
