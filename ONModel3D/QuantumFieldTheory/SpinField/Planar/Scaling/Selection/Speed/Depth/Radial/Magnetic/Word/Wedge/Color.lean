module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Symmetry
import Mathlib.Tactic.Ring

/-! An internally covariant sensor and a two-component finite table produce observable colors around any chosen center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset MeasureTheory NonGaussian Stress.Fixed TreeJet
open StatisticalMechanics PhaseDiagram
open Recovery.Layer.Match (Colors toggle toggle_apply exchange)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant turn color color_apply)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L r d : ℕ} {S : Finset Site} {z : Site} {ν : State}
    {D E : Set Site} {P : Sensor A 0 L} {V : Kernel (↥S → A) I}
    {T : Kernel (↥S → A) J} {Q : Model (↥S → A)}
    {e : Group3 → Equiv.Perm I} {β : Group3 →* Equiv.Perm A}
    {X : Fin 2 → I → ℝ}

theorem value_turn (hp : Covariant β (reader P))
    (hv : ∀ a : Group3, a.1 = 1 → Expense.Commutes V (Expense.flip (β a) ↥S) (e a))
    (hx : Vector e X) (a : Group3) (ha : a.1 = 1)
    {U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2} (hu : color a.2 = U)
    (z : Site) (i : Fin 2) (σ : Ω) :
    V.shifted P z (X (a.2.perm i)) (rotateConfig U σ) =
      a.2.sign i * V.shifted P z (X i) σ := by
  let τ := StatisticalMechanics.shift (-z) σ
  have h (x : Site) (b : A) :
      (P.read (rotateConfig U τ) x).mass (β a b) = (P.read τ x).mass b := by
    have he := hp a τ x b
    rw [turn,ha,hu,inv_one,map_one] at he
    exact he
  have hh (j : I) : V.obs P (e a j) (rotateConfig U τ) = V.obs P j τ := by
    change (∑ w : ↥S → A, (∏ t, (P.read (rotateConfig U τ) t.val).mass (w t)) *
      V.prob w (e a j)) = ∑ w : ↥S → A, (∏ t, (P.read τ t.val).mass (w t)) * V.prob w j
    symm
    refine Fintype.sum_equiv (Expense.flip (β a) ↥S) _ _ fun w => ?_
    exact (congrArg₂ (· * ·) (prod_congr rfl fun t _ => h t.val (w t)) (hv a ha w j)).symm
  change V.value P (X (a.2.perm i)) (rotateConfig U τ) = a.2.sign i * V.value P (X i) τ
  rw [Kernel.value,Kernel.value,mul_sum]
  symm
  exact Fintype.sum_equiv (e a) _ _ fun j => by rw [hh,hx a ha,mul_left_comm]

set_option maxHeartbeats 800000 in
theorem colors (hp : Covariant β (reader P))
    (hv : ∀ a : Group3, a.1 = 1 → Expense.Commutes V (Expense.flip (β a) ↥S) (e a))
    (hx : Vector e X) (z : Site) :
    Colors (fun i => V.shifted P z (X i)) where
  flip i j σ := by
    let a : Group3 := (1,⟨1,fun t => decide (i = t)⟩)
    have hu : color a.2 = toggle i := by
      refine LinearIsometryEquiv.ext fun x => PiLp.ext fun t => ?_
      refine (color_apply a.2 x t).trans (Eq.trans ?_ (toggle_apply i t x).symm)
      simp only [a,Signed.sign,decide_eq_true_eq]
      split_ifs <;> simp
    refine (value_turn hp hv hx a rfl hu z j σ).trans ?_
    simp only [a,Signed.sign,decide_eq_true_eq]
    split_ifs <;> simp
  swap i j σ := by
    let a : Group3 := (1,⟨Equiv.swap i j,fun _ => false⟩)
    have hu : color a.2 = exchange i j := by
      refine LinearIsometryEquiv.ext fun x => PiLp.ext fun t => ?_
      have hh := color_apply a.2 x (Equiv.swap i j t)
      change color a.2 x (Equiv.swap i j (Equiv.swap i j t)) = 1 * x (Equiv.swap i j t) at hh
      have h₀ : Equiv.swap i j (Equiv.swap i j t) = t := Equiv.swap_apply_self i j t
      exact (congrArg (fun q : Fin 2 => color a.2 x q) h₀.symm).trans
        (hh.trans (one_mul _))
    have he := value_turn hp hv hx a rfl hu z j σ
    change V.shifted P z (X (Equiv.swap i j j)) _ = 1 * _ at he
    rw [Equiv.swap_apply_right,one_mul] at he
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
