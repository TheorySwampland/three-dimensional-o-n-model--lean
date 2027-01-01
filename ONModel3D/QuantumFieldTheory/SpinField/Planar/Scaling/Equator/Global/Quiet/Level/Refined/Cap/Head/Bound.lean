module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Fee
import Mathlib.Tactic.Positivity

/-! The three exterior prices and the finite-mesh interpolation
bound the complete fixed part by a single quarter norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Corner.Mix (reading)
open Belt (Paid gaps)
open Cap.Window (head)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {P Q R B : VonNeumannAlgebra H}
    {U : Motion H} {Ω x : H} {Y : H →L[ℂ] H} {s : ℝ}

theorem bound [TopologicalSpace.SeparableSpace H] (w : Vacuum Ω) (l : Ladder P Q R Ω)
    (h : Paid Ω P Q R) (hl : R ≤ B) (hi : M ∅ ≤ P) (ho : Apart (M ∅) Q)
    (he : Approximable (M ∅)) (k : Rail.Prices P Q R Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hu : U Ω = Ω) (hb : conjugate U B = B)
    (hp : conjugate U P = P) (hq : conjugate U Q = Q) (hr : conjugate U R = R)
    (hm : conjugate U (M ∅) = M ∅) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y ∈ B.commutant, ‖Y Ω‖ = 1 →
      |head P Q R M (Y Ω) Ω| ≤ C * ‖Gap.average u v U Y‖ := by
  obtain ⟨D,hD,hp'⟩ := polynomial w l h k hl hi
  obtain ⟨C,hC,hg⟩ := Plate.centered u v w.unit hu hb
    (fixed hu hp hq hr hm) (affine w l h hl hi ho he) hp' hD
  refine ⟨C,hC,fun Y hy hx => ?_⟩
  simpa only [vacuum w.unit,sub_zero] using hg Y hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head
end
