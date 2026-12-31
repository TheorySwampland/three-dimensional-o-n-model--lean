module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Window
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Pick the spectral gap before the physical model and the
response width after the short period. A single width leaves room
for the radius loss and the final finite-row selection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network Filter
open Eliminate (low)
open Letter.Period.Magnetic.Placement (loss)
open scoped Topology

variable {Q : FieldLaw 2} {Δ σ : ℝ} {κ : Type}

theorem spectral (s : Flow.Spectrum Q Δ) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ ∧ Δ + 4*σ < 3/2 ∧ low Q Δ (Δ+4*σ) = low Q Δ Δ := by
  obtain ⟨δ,hδ,h⟩ := Flow.Slot.window s
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with σ hσ hs
  change σ < δ at hs
  exact ⟨hσ,(h σ hσ hs.le).1,(h σ hσ hs.le).2.1⟩

theorem widths (F : Flow.Frame κ) (hσ : 0 < σ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1/10 ∧ loss F t ≤ σ ∧
      t/2 < t ∧ t < 2*t ∧ 2*t + 2*t ≤ 1 := by
  have ht : Tendsto (loss F) (𝓝[>] 0) (𝓝 0) := by
    have he : Continuous (loss F) := continuous_id.mul continuous_const
    simpa only [loss,zero_mul] using (he.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const hσ,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))] with t hp hl hu
  change 0 < t at hp
  change t < 1/10 at hu
  exact ⟨hp,hu.le,hl.le,half_lt_self hp,by linarith only [hp],by linarith only [hu]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
