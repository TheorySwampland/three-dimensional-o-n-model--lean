module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Zero

/-! The current correlations of a periodic prism in a homogeneous field have a
weighted sum which is bounded uniformly in the periods. Their full sum is
therefore carried by a fixed box of lattice sites up to a small error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large (wedge contact prismMap)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldLaw total)
open Slab (act torusKernel torusKernel_nonneg currentMean contactMean later later_eq reach Plate
  abs_currentMean_le weighted_sum_le lift_mem_box map_lift lift reach_step reach_nonneg
  fieldStiffness prismCovering fieldCurvature_eq eventually_fieldCurvature_ge)
open Twist (link continuous_link)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h r : ℝ}


theorem mean_act_eq {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T)
    (F : (T → Spin N) → ℝ) :
    mean (act i Prod.fst (FixedCenter.Large.target p) (fun _ => β) fun _ => h) F =
      ∫ η, F η ∂(fieldLaw β p i h).toMeasure := by
  rw [← Twist.mean_field]
  refine congrArg (mean · _) (funext fun σ => ?_)
  rw [show FixedCenter.Large.action (N := N) β p = LayerBridge.Capacity.exchange Prod.fst
    (FixedCenter.Large.target p) (fun _ => β) from FixedCenter.Large.Plane.action_eq β p]
  simp only [act, projection, total, Finset.mul_sum]

theorem link_basic (x : Site) (σ : SpinConfiguration N) :
    link β (basicRotation i j) (0, true) x σ =
      β * wedge i j (σ x) (σ (x + Pi.single 0 1)) := current_basic 0 x σ

section Prism

variable {L M : ℕ} [NeZero L] [NeZero M]

omit [NeZero L] [NeZero M] in
theorem later_map (x : Site) : later (prismMap L M x) = prismMap L M (x + Pi.single 0 1) := by
  rw [later_eq, map_add]
  congr 1
  simp only [prismMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_eq_same, Int.cast_one, ne_eq,
    one_ne_zero, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne, Int.cast_zero]
  rfl

/-- The current correlations of a prism with an exponential weight. -/
theorem weighted_current_le (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 < h) (hr : 0 ≤ r)
    (hs : 12 * (β * (Real.exp r - 1)) ≤ h) :
    ∑ z : ZMod L × Plate M, Real.exp (r * reach z) * |currentMean (N := N) i j β h L M z| ≤
      (2 + 2 * Real.exp r) * (2 / h) := by
  let Q := torusKernel (N := N) i j β h (prismMap L M)
  let w (z : ZMod L × Plate M) := Real.exp (r * reach z)
  let e : ZMod L × Plate M := (1, 0)
  have hQ : ∀ z, 0 ≤ Q z := torusKernel_nonneg hij hβ
  have hw (z : ZMod L × Plate M) : w z ≤ Real.exp r * w (z + e) ∧ w (z + e) ≤ Real.exp r * w z := by
    have h1 := abs_le.mp (reach_step z 0)
    rw [show FixedCenter.Large.target (prismMap L M) (z, 0) = z + e from
      (Slab.target_time z.1 z.2).trans (later_eq z)] at h1
    simp only [w, ← Real.exp_add]
    constructor <;> refine Real.exp_le_exp.mpr ?_ <;>
      nlinarith only [h1.1, h1.2, hr]
  have h1 (z : ZMod L × Plate M) : w z * |currentMean (N := N) i j β h L M z| ≤
      2 * (w z * Q z) + Real.exp r * (w (z + e) * Q (z + e)) +
        Real.exp r * (w (z - e) * Q (z - e)) := by
    have h2 := mul_le_mul_of_nonneg_left (abs_currentMean_le (N := N) (h := h) hij hβ z)
      (Real.exp_pos (r * reach z)).le
    have h3 := mul_le_mul_of_nonneg_right (hw z).1 (hQ (z + e))
    have h4 := mul_le_mul_of_nonneg_right (hw (z - e)).2 (hQ (z - e))
    rw [sub_add_cancel] at h4
    change w z * _ ≤ w z * (2 * Q z + Q (z + e) + Q (z - e)) at h2
    linarith only [h2, h3, h4]
  have e1 : ∑ z, w (z + e) * Q (z + e) = ∑ z, w z * Q z :=
    Equiv.sum_comp (Equiv.addRight e) fun z => w z * Q z
  have e2 : ∑ z, w (z - e) * Q (z - e) = ∑ z, w z * Q z :=
    Equiv.sum_comp (Equiv.subRight e) fun z => w z * Q z
  have h5 : ∑ z, w z * Q z ≤ 2 / h := weighted_sum_le (N := N) hij hβ hh hr hs
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, e1, e2]
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 + 2 * Real.exp r)
  linarith only [h6]

/-- The sum of the correlations is carried by a box. -/
theorem sum_current_ge (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 < h) (hr : 0 ≤ r)
    (hs : 12 * (β * (Real.exp r - 1)) ≤ h) (R : ℕ)
    (hp : Set.InjOn (prismMap L M) (box R : Set Site)) :
    ∑ x ∈ box R, currentMean (N := N) i j β h L M (prismMap L M x) -
      Real.exp (-(r * R)) * ((2 + 2 * Real.exp r) * (2 / h)) ≤
        ∑ z, currentMean (N := N) i j β h L M z := by
  classical
  let c := currentMean (N := N) i j β h L M
  let S := (box R).image (prismMap L M)
  have h1 : ∑ x ∈ box R, c (prismMap L M x) = ∑ z ∈ S, c z := (Finset.sum_image hp).symm
  have h2 (z : ZMod L × Plate M) (hz : z ∈ Finset.univ \ S) :
      -(Real.exp (-(r * R)) * (Real.exp (r * reach z) * |c z|)) ≤ c z := by
    have h3 : (R:ℝ) < reach z := by
      by_contra hc
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr
        ⟨lift z, lift_mem_box (not_lt.mp hc), map_lift z⟩)
    have h4 : 1 ≤ Real.exp (-(r * R)) * Real.exp (r * reach z) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith only [h3, hr])
    rw [← mul_assoc]
    have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg (c z))
    linarith only [h5, neg_abs_le (c z)]
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h3
  have h4 : ∑ z ∈ Finset.univ \ S, Real.exp (r * reach z) * |c z| ≤
      (2 + 2 * Real.exp r) * (2 / h) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (weighted_current_le hij hβ hh hr hs)
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(r * R))).le
  change ∑ x ∈ box R, c (prismMap L M x) - _ ≤ ∑ z, c z
  rw [h1, ← Finset.sum_sdiff (Finset.subset_univ S)]
  linarith only [h3, h5]

end Prism

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
