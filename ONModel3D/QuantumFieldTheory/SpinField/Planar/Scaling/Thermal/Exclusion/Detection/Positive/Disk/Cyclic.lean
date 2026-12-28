module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Action

/-! Approximation by local preparations implies cyclicity in the
actual Gibbs fibers, with no lower bound on the vacuum density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Cross.Plane (State)

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i)
  {v w : ι → State}

/-- Local preparations in an inner square. Operator bounds may
depend on the trial state and accuracy, uniformly along the filter. -/
def Prepares (l : Filter ι) (hd : ∀ i, 1 ≤ d i) (w v : ι → State) : Prop :=
  ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ i in l, ∃ T : Square.Map (d i),
    ‖T‖ ≤ C ∧ dist (v i) ((extension (hd i)).act T (w i)) < δ

theorem cyclic (hp : Prepares l hd w v) :
    Collar.Cyclic l (fun i => fiber (hd i) (w i)) (fun i => fiber (hd i) (v i)) := by
  intro ε hε
  obtain ⟨C,hC⟩ := hp (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi
  obtain ⟨T,ht,he⟩ := hi
  refine ⟨_,?_,action_le (hd i) ht (w i)⟩
  rw [← map_sub,LinearIsometry.norm_map,← dist_eq_norm]
  exact (pow_le_pow_left₀ dist_nonneg he.le 2).trans_eq (Real.sq_sqrt hε.le)

theorem prepares_of_local (T : ∀ i, Square.Map (d i)) {C : ℝ}
    (hc : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (he : Tendsto (fun i => dist (v i) ((extension (hd i)).act (T i) (w i))) l (𝓝 0)) :
    Prepares l hd w v := by
  intro δ hδ
  refine ⟨C,?_⟩
  filter_upwards [hc,he.eventually_lt_const hδ] with i hi hj
  exact ⟨T i,hi,hj⟩

theorem prepares_refl (w : ι → State) : Prepares l hd w w := by
  intro δ hδ
  refine ⟨1,.of_forall fun i => ⟨ContinuousLinearMap.id ℝ _,?_,?_⟩⟩
  · exact ContinuousLinearMap.norm_id_le
  have he : (extension (hd i)).act (ContinuousLinearMap.id ℝ _) (w i) = w i := by
    refine on_products (hd i) (B := ContinuousLinearMap.id ℝ State) ?_ _
    intro U x
    rw [intertwines (hd i) U]
    rfl
  rwa [he,dist_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
