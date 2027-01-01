module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Nonlinear

/-! The finite solve supplies the exact reverse law at every homogeneous order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Update.Power (update extract update_form)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Jet (point layers source term)
open Marginal.Field (linear_last omit_last)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (Y : Jet.Field q) (F : Jet.Law A s) (j : ℕ)

local notation "p₀" => positive (hq j) hκ
local notation "p₁" => positive (hq (j+1)) hκ
local notation "u" => point hκ hq Y F j

theorem entire (ht : K.push (q j) = q (j+1)) (n : ℕ)
    (he : Interior.defect hc hκ hq (F n) (layers hκ hq Y n) j =
      (source hc hκ hq Y F n j).2) (f : Test A s) :
    coeff (n+1) (weighted (Update.average p₁ s) (fun d => F d (j+1))
      (Posterior.projection hc p₀ u (le_refl s) (fun z => C (f z)))) = F n j f := by
  have h := formula hc p₀ p₁ ht u f n
  rw [nonlinear hc hκ hq Y F j,Prod.snd_add,linear hc hκ hq Y F j ht,
    ← he] at h
  refine h.trans ?_
  rw [Interior.defect,LinearMap.add_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.sub_apply]
  abel

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
