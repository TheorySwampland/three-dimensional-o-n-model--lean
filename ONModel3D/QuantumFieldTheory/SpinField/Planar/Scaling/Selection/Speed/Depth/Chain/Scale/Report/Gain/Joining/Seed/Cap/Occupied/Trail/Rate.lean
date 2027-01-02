module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the loss before the magnetic width. The horizon exponent covers both first records and the shared exterior estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail

open Network Network.Flow
open Spherical.Atlas.Gap (outerCost outerCost_pos)
open Real (log exp)

variable {κ : Type} {F : Frame κ} {ζ σ H m : ℝ}

open History

def coefficient (F : Frame κ) := 1 + 2*gapRate F.ratio.val*outerCost

def rate (F : Frame κ) (ζ : ℝ) := ζ*coefficient F

theorem coefficient_pos (F : Frame κ) : 0 < coefficient F := by
  have hg := gapRate_pos F.ratio.val
  have he := outerCost_pos
  unfold coefficient
  positivity

structure Suitable (F : Frame κ) (ζ σ H m : ℝ) : Prop where
  positive : 0 < ζ
  horizon : rate F ζ ≤ σ
  cell : rate F ζ + ζ*gapRate F.ratio.val*(Cloud.tax H + Cloud.shell m) ≤ 1

theorem suitable (F : Frame κ) (H m : ℝ) (hσ : 0 < σ) :
    ∃ δ > (0:ℝ), ∀ ζ ∈ Set.Ioc (0:ℝ) δ, Suitable F ζ σ H m := by
  let A := coefficient F + gapRate F.ratio.val*(Cloud.tax H + Cloud.shell m)
  have ht := coefficient_pos F
  have hp : 0 < 1 + |A| := by positivity
  refine ⟨min (σ/coefficient F) (1/(1+|A|)),by positivity,?_⟩
  rintro ζ ⟨hζ,hδ⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ
  refine ⟨hζ,(le_div_iff₀ ht).mp h₁,?_⟩
  have hd : ζ*A ≤ 1 := (mul_le_mul_of_nonneg_left
    ((le_abs_self A).trans (le_add_of_nonneg_left zero_le_one)) hζ.le).trans
      ((le_div_iff₀ hp).mp h₂)
  unfold A at hd
  unfold rate
  linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail
end
