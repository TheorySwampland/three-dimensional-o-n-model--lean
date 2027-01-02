module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Constant
import Mathlib.Tactic.Ring

/-! Regard the actual panel as a series-linear functional and identify restrictions exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition

open Finset
open PowerSeries (coeff)
open WordJet (Direction)
open scoped Classical

variable {Ω : Type} {k : ℕ}

open Reference
open Recovery.Letter (Word)
open Actual
open Actual.Jet (Fields Laws)
open Actual.Ancestor.Advance (panel_read weighted)
open Potential.Posterior (crop)
open Backward (signed_read signed)
open Density.Terminal (defect)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ} {n H N : ℕ}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ)

def read (hn : n ≤ S s) : (Word A n → Direction) →ₗ[Direction] Direction where
  toFun := panel_read hκ hq F s x i hn
  map_add' g f := by
    simp only [panel_read,weighted,crop,Function.comp_apply,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c g := by
    simp only [panel_read,weighted,crop,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem subtract (hn : n ≤ H) (hH : H ≤ S s) (f g : Word A n → Direction)
    (V : Word A H → Direction) :
    defect hκ hq F T s x i hn hH f V - defect hκ hq F T s x i hn hH g V =
      defect hκ hq F T s x i hn hH (f-g) V := by
  unfold defect
  simp only [signed_read,signed,panel_read,weighted,crop,Function.comp_apply,
    Pi.mul_apply,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_mul]
  ring

theorem extend (hn : n ≤ H) (hH : H ≤ N) (hN : N ≤ S s) (f : Word A n → Direction)
    (V : Word A H → Direction) :
    defect hκ hq F T s x i le_rfl hN (crop (hn.trans hH) f) (crop hH V) =
      defect hκ hq F T s x i hn (hH.trans hN) f V := by
  rfl

theorem unit (hn : n ≤ S s) (hF : ∀ j < k, F s x j i 1 = 0) (z : Direction) :
    ∀ j ≤ k, coeff j (read hκ hq F s x i hn (fun _ => z)) = coeff j z :=
  fun _ hj => Terminal.panel_constant hκ hq F s x i (fun d hd => hF d (hd.trans_le hj)) hn z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition
end
