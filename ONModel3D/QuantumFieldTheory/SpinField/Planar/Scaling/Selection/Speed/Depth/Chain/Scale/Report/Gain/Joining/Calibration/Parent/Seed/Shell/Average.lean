module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell.Space

/-! Distribute the contact label uniformly outside the occupied support while retaining the entire graph at its exact original cost bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell

open Finset Network Acceleration
open Recovery.Letter.Restart.Symmetry (Space site site_add site_box)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {X Y : Finset Site} {x y : Site}

variable {B : Type} [MeasurableSpace B]

def relocate (z : Site) (p : Site × B) : Site × B := (z,p.2)

theorem measurable_relocate (z : Site) : Measurable (relocate (B := B) z) :=
  measurable_const.prodMk measurable_snd

def average (X : Finset Site) (μ : N (Site × B)) :=
  ((shell X).card : ℝ)⁻¹ • ∑ z ∈ shell X, N.reindex (relocate z) (measurable_relocate z) μ

def atSite (z : Site) := N.pre (relocate (B := B) z) (measurable_relocate z)

@[simp] theorem atSite_apply (z : Site) (f : Table.Map (Site × B)) (p : Site × B) :
    atSite z f p = f (z,p.2) := by rw [atSite,N.pre_apply]; rfl

theorem cost (X : Finset Site) (μ : N (Site × B)) : ‖average X μ‖ ≤ ‖μ‖ := by
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weight X))]
  refine (inv_mul_le_iff₀ (weight X)).mpr ?_
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (g := fun _ => ‖μ‖) fun z _ => N.reindex_bound _ _ μ).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem scalar (X : Finset Site) (μ : N (Site × B)) (c : ℝ) :
    average X (c • μ) = c • average X μ := by
  simp only [average,map_smul,← smul_sum]
  exact smul_comm _ _ _

theorem evaluate (X : Finset Site) (μ : N (Site × B)) (f : Table.Map (Site × B)) :
    N.eval _ (average X μ) f =
      ((shell X).card : ℝ)⁻¹ * ∑ z ∈ shell X, N.eval _ μ (atSite z f) := by
  simp only [average,map_smul,map_sum,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    N.eval_reindex,atSite]

theorem measurable_average {Ω : Type} [MeasurableSpace Ω] (X : Finset Site)
    {μ : Ω → N (Site × B)} (h : ∀ f, Measurable fun w => N.eval _ (μ w) f)
    (f : Table.Map (Site × B)) :
    Measurable fun w => N.eval _ (average X (μ w)) f := by
  simp_rw [evaluate]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ => h _)

theorem same (X : Finset Site) (μ : N (Site × B)) (f g : Table.Map (Site × B))
    (h : ∀ z ∈ shell X, ∀ p : Site × B, f (z,p.2) = g p) :
    N.eval _ (average X μ) f = N.eval _ μ g := by
  have he (z) (hz : z ∈ shell X) : atSite z f = g :=
    Table.ext fun p => (atSite_apply z f p).trans (h z hz p)
  have hv : ∑ z ∈ shell X, N.eval _ μ (atSite z f) = ∑ _z ∈ shell X, N.eval _ μ g :=
    sum_congr rfl fun z hz => by rw [he z hz]
  rw [evaluate,hv,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ (weight X).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell
end
