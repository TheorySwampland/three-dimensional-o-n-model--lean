module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Word
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Recover the low input from the finite family of word coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Finset
open scoped Classical

variable {I E V : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : I → V →L[ℝ] ℝ) (J : V →L[ℝ] E) (U : I → E) (R : I → V)

def Dual (p : I → V →L[ℝ] ℝ) (R : I → V) : Prop :=
  ∀ x, ∑ i, p i x • R i = x

theorem dual (hp : ∀ x, (∀ i, p i x = 0) → x = 0) : ∃ R, Dual p R := by
  let L := LinearMap.pi (fun i => (p i).toLinearMap)
  have ht : LinearMap.ker L = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hp x (fun i => congrFun (LinearMap.mem_ker.mp hx) i)
  obtain ⟨A,hA⟩ := L.exists_leftInverse_of_injective ht
  refine ⟨fun i => A (Pi.single i 1),fun x => ?_⟩
  have he : ∑ i, p i x • (Pi.single i 1 : I → ℝ) = L x := by
    funext j
    simp [Pi.single_apply,L]
  simp only [← map_smul,← map_sum,he]
  exact DFunLike.congr_fun hA x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
