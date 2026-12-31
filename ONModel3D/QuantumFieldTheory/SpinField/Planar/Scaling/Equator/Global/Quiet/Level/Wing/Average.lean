module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Size
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine the hinge bills at the four support readings into
one integrable upper bound for an individual curvature. The zero
curvature is excluded only after taking the average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Filter MeasureTheory
open Strong.Hinge (Paid Priced Average zone)
open Pivot.Tent (chip tip width)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {X : H}
    {l₀ δ t L C : ℝ}

theorem amount_average (h : Size l₀ δ t L) (hc : 0 ≤ C)
    (hp : Priced X M l₀ δ C) :
    Average (Amount X M t L C) (10^73*C*weight L) := by
  have hs := h.small.1
  have hw := mul_nonneg hc (weight_pos h.unit).le
  have hr := (hp _ h.short (4*tip L) (by unfold tip chip; positivity)
    h.tip_price).mono (h.reverse_cost hc)
  have hl := (hp _ h.outer (Pivot.Tent.width L) (by unfold Pivot.Tent.width; positivity)
    h.reference).mono (h.outer_cost hc)
  have hu : 0 ≤ 10^70*C*weight L := by linarith only [hw]
  have he : Average (fun _ y => basic L C ≤ y) (22*(10^70*C*weight L)) :=
    Average.constant hu (fun _ _ => basic_bound h.unit hc)
  obtain ⟨A,hA,iA,pA,bA,aA⟩ := he
  obtain ⟨B,hB,iB,pB,bB,aB⟩ := hl
  obtain ⟨D,hD,iD,pD,bD,aD⟩ := hr.reverse
  obtain ⟨E,hE,iE,pE,bE,aE⟩ := hr
  refine ⟨fun u => A u+B u+D u+E u,((hA.add hB).add hD).add hE,
    ((iA.add iB).add iD).add iE,fun u => by linarith only [pA u,pB u,pD u,pE u],?_,?_⟩
  · have hab : Integrable (fun u => A u+B u) := iA.add iB
    have habd : Integrable (fun u => A u+B u+D u) := hab.add iD
    rw [integral_add habd iE,integral_add hab iD,integral_add iA iB]
    linarith only [bA,bB,bD,bE,hw]
  filter_upwards [aA,aB,aD,aE,Measure.ae_ne volume (0:ℝ)] with u h₁ h₂ h₃ h₄ hn
  intro hz
  specialize h₁ hz
  refine ⟨hn,?_,?_,(h₂ hz).mono ?_,(h₄ hz).mono ?_,(h₃ hz).mono ?_⟩ <;>
    linarith only [pA u,pB u,pD u,pE u,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
