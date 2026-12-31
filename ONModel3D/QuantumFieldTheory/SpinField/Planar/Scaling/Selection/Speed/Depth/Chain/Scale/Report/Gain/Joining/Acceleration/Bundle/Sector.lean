module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Recenter
import Mathlib.Tactic.Positivity

/-! The array carries one unweighted slot at each singleton.
Each higher support stores its graph times a chosen exponential
price. The ambient space is independent of that price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

abbrev SupportIndex := {X : Finset Site // 2 ≤ X.card}

abbrev Sector (F : Frame κ) (u r : ℝ) :=
  Section (fun X : SupportIndex => Space F u r X.val)

abbrev Activity (F : Frame κ) (u r : ℝ) := Sheet Site (Mass F u) × Sector F u r

def weight (A : ℝ) (X : Finset Site) := A^(X.card-1)

theorem weight_pos (hA : 0 < A) (X : Finset Site) : 0 < weight A X := pow_pos hA _

theorem weight_single (A : ℝ) (x : Site) : weight A {x} = 1 := by simp [weight]

def singleton (F : Frame κ) (u r : ℝ) (x : Site) :
    Activity F u r →L[ℝ] Space F u r {x} :=
  (Start.move F u r x).comp ((Support.toSingle r).comp
    ((get (fun _ => Mass F u) x).comp (fst ℝ _ _)))

theorem singleton_apply (x : Site) (w : Activity F u r) :
    singleton F u r x w = Start.move F u r x (Support.toSingle r (w.1 x)) := rfl

theorem singleton_norm (x : Site) (w : Activity F u r) :
    ‖singleton F u r x w‖ ≤ ‖w‖ := by
  rw [singleton_apply]
  exact (N.reindex_bound _ _ _).trans ((N.reindex_bound _ _ _).trans
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero w.1 x).trans (norm_fst_le w)))

def higher (F : Frame κ) (u r A : ℝ) (X : SupportIndex) :
    Activity F u r →L[ℝ] Space F u r X.val :=
  (weight A X.val)⁻¹ • ((get (fun X : SupportIndex => Space F u r X.val) X).comp (snd ℝ _ _))

theorem higher_apply (x : SupportIndex) (w : Activity F u r) :
    higher F u r A x w = (weight A x.val)⁻¹ • w.2 x := rfl

theorem higher_norm (hA : 0 < A) (x : SupportIndex) (w : Activity F u r) :
    ‖higher F u r A x w‖ ≤ (weight A x.val)⁻¹ * ‖w‖ := by
  rw [higher_apply,norm_smul_of_nonneg (inv_pos.mpr (weight_pos hA x.val)).le]
  exact mul_le_mul_of_nonneg_left
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero w.2 x).trans (norm_snd_le w))
    (inv_pos.mpr (weight_pos hA x.val)).le


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
