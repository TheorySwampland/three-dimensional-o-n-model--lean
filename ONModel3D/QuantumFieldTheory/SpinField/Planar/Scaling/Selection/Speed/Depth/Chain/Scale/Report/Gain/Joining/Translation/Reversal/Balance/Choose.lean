module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Price

/-! Only an address outside the active chart is replaced. A genuine old-letter address is kept, even when the initial visits do not yet cover the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Calibration.Parent.Seed
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {η θ : Wide}
    (D : Bare F u r X η θ B)

variable {W : Type} [MeasurableSpace W]

def redirect (X : Finset Site) (k : Site) (p : Site × W) : Site × W :=
  (if p.1 ∈ X then p.1 else k,p.2)

theorem measurable_redirect (X : Finset Site) (k : Site) :
    Measurable (redirect (W := W) X k) :=
  (Measurable.ite (measurable_fst X.measurableSet) measurable_fst measurable_const).prodMk
    measurable_snd

def directed (X : Finset Site) (k : Site) (f : Table.Map (Site × W)) :=
  N.pre (redirect X k) (measurable_redirect X k) f

theorem directed_at (X : Finset Site) (k : Site) (f : Table.Map (Site × W)) (p : Site × W) :
    directed X k f p = f (if p.1 ∈ X then p.1 else k,p.2) := N.pre_apply ..

def spread (X : Finset Site) (μ : N (Site × W)) :=
  ((Shell.shell X).card : ℝ)⁻¹ • ∑ k ∈ Shell.shell X,
    N.reindex (redirect X k) (measurable_redirect X k) μ

theorem spread_eval (X : Finset Site) (μ : N (Site × W)) (f : Table.Map (Site × W)) :
    N.eval _ (spread X μ) f =
      ((Shell.shell X).card : ℝ)⁻¹ * ∑ k ∈ Shell.shell X, N.eval _ μ (directed X k f) := by
  simp only [spread,map_smul,map_sum,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    N.eval_reindex,directed]

theorem spread_cost (X : Finset Site) (μ : N (Site × W)) : ‖spread X μ‖ ≤ ‖μ‖ := by
  rw [spread,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Shell.weight X))]
  refine (inv_mul_le_iff₀ (Shell.weight X)).mpr ((norm_sum_le _ _).trans ?_)
  exact (sum_le_sum (g := fun _ => ‖μ‖) fun k _ => N.reindex_bound _ _ μ).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem spread_scale (X : Finset Site) (μ : N (Site × W)) (a : ℝ) :
    spread X (a • μ) = a • spread X μ := by
  simp only [spread,map_smul,← smul_sum]
  exact smul_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
