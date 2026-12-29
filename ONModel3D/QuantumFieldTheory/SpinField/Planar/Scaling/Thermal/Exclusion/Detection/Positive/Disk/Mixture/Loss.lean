module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Atom

/-! The error of a finite conditional mixture controls the
probability of each plane event by its loss plus one redraw
probability per report. -/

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

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

variable {m : ℕ} (A : Fin m → Report)

def mixture (σ : Angle) := ∑ j, (A j).atom S σ

theorem mixture_integrable : Integrable (mixture S A) (redrawn S) :=
  integrable_finsetSum _ (fun j _ => (A j).atom_integrable S)

def loss := ∫ σ, |density S σ - mixture S A σ| ∂redrawn S

theorem loss_nonneg : 0 ≤ loss S A := integral_nonneg fun _ => abs_nonneg _

theorem mixture_event {s : Set Angle} (hs : MeasurableSet s)
    {δ : ℝ} (hd : 0 ≤ δ) (hr : ∀ σ, redraw S s σ ≤ δ) :
    (∫ σ in s, mixture S A σ ∂redrawn S) ≤ m * δ := by
  unfold mixture
  rw [integral_finsetSum _ (fun j _ => (A j).atom_integrable S |>.restrict)]
  refine (Finset.sum_le_sum (fun j _ => (A j).atom_event S hs hd hr)).trans ?_
  simp

theorem test_event {s : Set Angle} (hs : MeasurableSet[observed 2 (plane 0)] s)
    {δ : ℝ} (hd : 0 ≤ δ) (hr : ∀ σ, redraw S s σ ≤ δ) :
    vacuum.real s ≤ loss S A + m * δ := by
  let f := fun σ => density S σ - mixture S A σ
  have hi : Integrable f (redrawn S) :=
    (density_integrable S).sub (mixture_integrable S A)
  have hh : (∫ σ in s, f σ ∂redrawn S) ≤ loss S A := by
    refine (integral_mono_ae hi.restrict hi.abs.restrict
      (.of_forall fun _ => le_abs_self _)).trans ?_
    exact setIntegral_le_integral hi.abs (.of_forall fun _ => abs_nonneg _)
  unfold f at hh
  rw [integral_sub (density_integrable S).restrict
    (mixture_integrable S A).restrict,density_mass S hs] at hh
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl (mixture_event S A hs.1 hd hr))

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
