module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local volume is charged only through its own cutoff, then through the surrounding sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius

open MeasureTheory Set Network.Volume
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {I J : Type} {κ : I → Type} [Fintype I] [Fintype J] [∀ i, Fintype (κ i)]
    {y : ∀ i, κ i → Point 2} {s : ∀ i, κ i → ℝ} {R : I → ℝ}
    {z : J → Point 2} {a : J → ℝ}

def labels {E : Type} (f : ∀ i, κ i → E) : (Σ i, κ i) → E :=
  fun t => f t.1 t.2

def Rooted (y : ∀ i, κ i → Point 2) (R : I → ℝ) (z : J → Point 2) (a : J → ℝ) : Prop :=
  ∀ i k, ∃ j, a j ≤ R i ∧ QFTInfra.Foundation.radius (y i k - z j) ≤ 2 * a j

theorem Rooted.mass_rooted (h : Rooted y R z a) (s : ∀ i, κ i → ℝ) {u : ℝ} (hu : 0 < u) :
    Network.Volume.mass (labels y) (labels s) u ≤
      Network.Volume.mass z a (3*u) + ∑ i, (Ioc 0 (R i)).indicator (Network.Volume.mass (y i) (s i)) u := by
  let E i := if u ∈ Ioc 0 (R i) then balls (y i) (s i) u else ∅
  have hsub : balls (labels y) (labels s) u ⊆ balls z a (3*u) ∪ ⋃ i, E i := by
    intro x hx
    obtain ⟨⟨i,k⟩,hk,hx⟩ := mem_iUnion.mp hx
    by_cases hi : u ∈ Ioc 0 (R i)
    · refine Or.inr (mem_iUnion.mpr ⟨i,?_⟩)
      simp only [E,ite_eq_left hi]
      exact mem_iUnion.mpr ⟨k,hk,hx⟩
    obtain ⟨j,hj,hkj⟩ := h i k
    have ht : R i < u := lt_of_not_ge (fun hu' => hi ⟨hu,hu'⟩)
    refine Or.inl (mem_iUnion.mpr ⟨j,by linarith only [hu,hj,ht],Metric.mem_ball.mpr ?_⟩)
    have hx' : dist x (Network.Volume.center (y i k)) < u := Metric.mem_ball.mp hx
    rw [← dist_center] at hkj
    exact (dist_triangle x (Network.Volume.center (y i k)) (Network.Volume.center (z j))).trans_lt (by
      linarith only [hx',hkj,ht,hj])
  have hfin : volume (⋃ i, E i) < ⊤ := by
    refine (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ => ?_)
    unfold E
    split_ifs
    · exact mass_finite _ _ _
    · simp
  calc
    _ ≤ volume.real (balls z a (3*u) ∪ ⋃ i, E i) := measureReal_mono hsub
      (measure_union_lt_top (mass_finite _ _ _) hfin).ne
    _ ≤ volume.real (balls z a (3*u)) + volume.real (⋃ i, E i) := measureReal_union_le _ _
    _ ≤ _ := by
      refine add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun i _ => ?_))
      by_cases hi : u ∈ Ioc 0 (R i)
      · simp only [E,ite_eq_left hi,indicator_of_mem hi,Network.Volume.mass,le_refl]
      · simp only [E,ite_eq_right hi,indicator_of_notMem hi,measureReal_empty,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius
end
