module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Make the scalar prediction invariant before multiplying by either magnetic color. Rotation changes neither the free first moment nor the order of the exterior estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Finset Real TreeJet WordJet PowerSeries
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Expense (Invariant Same Commutes action flip)
open scoped Classical

local notation "G" => Recovery.Letter.Restart.Symmetry.Spin

variable {A I : Type} [Fintype A] [Fintype I] {L n k : ℕ} {S T : Finset Site}
    {U : Set Site} {p : Site} {P : Sensor A 0 L} {β : Group3 →* Equiv.Perm A}
    {V : Kernel (↥S → A) I} {e : Equiv.Perm I} {a : Group3}
    {Q : Model (↥S → A)} {X : (↥S → A) → Direction}
    {r M η : ℝ} {f : I → Direction}

omit [Fintype A] in
theorem guard_turn (b : Equiv.Perm A) (h : Guard k r U X M) :
    Guard k r U (X ∘ flip b ↥S) M :=
  ⟨h.nonneg,fun _ _ he => h.region _ _ (fun i hi => congrArg b (he i hi)),
    fun _ => h.bound _⟩

omit [Fintype A] in
theorem report_turn (b : Equiv.Perm A) (hv : Commutes V (flip b ↥S) e) (f : I → Direction) :
    TreeJet.report V (f ∘ e) = TreeJet.report V f ∘ flip b ↥S := by
  funext x
  simp only [TreeJet.report,Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by rw [hv x i]

theorem prediction_turn (b : Equiv.Perm A) (hv : Commutes V (flip b ↥S) e)
    (hq : Invariant Q k (flip b ↥S)) (hx : ∀ x, Same k (X (flip b ↥S x)) (X x))
    (h : Prediction Q k r U V X f M η) : Prediction Q k r U V X (f ∘ e) M η := by
  refine ⟨⟨h.link.left,?_,h.link.nonneg,?_⟩,fun i => h.bound (e i)⟩
  · rw [report_turn b hv]
    exact guard_turn b h.link.right
  intro D F H hd hF
  let F' := F ∘ flip b.symm ↥S
  have he (x : ↥S → A) : F' (flip b ↥S x) = F x := by
    apply congrArg F
    funext i
    exact b.symm_apply_apply _
  have h₁ : Same k (Q.law (X*F')) (Q.law (X*F)) := by
    refine Axial.law_swap hq fun x => ?_
    rw [Pi.mul_apply,Pi.mul_apply,he]
    exact (hx x).mul (fun _ _ => rfl)
  have h₂ : Same k (Q.law (TreeJet.report V f * F'))
      (Q.law (TreeJet.report V (f ∘ e) * F)) := by
    refine Axial.law_swap hq fun x => ?_
    rw [Pi.mul_apply,Pi.mul_apply,he,report_turn b hv]
    exact fun _ _ => rfl
  have he' : Same k (Q.law (X*F') - Q.law (TreeJet.report V f * F'))
      (Q.law (X*F) - Q.law (TreeJet.report V (f ∘ e) * F)) := by
    intro i hi
    rw [map_sub,map_sub,h₁ i hi,h₂ i hi]
  rw [← same_norm he']
  exact h.link.test hd (guard_turn b.symm hF)

theorem scalar_prediction {V : Kernel (↥S → A) (↥T → A)} {u : (↥T → A) → Direction}
    (hp : Covariant β (reader P)) (hh : V.Housed P p n)
    (hc : ∀ a : Group3, a.1 = 1 → Commutes V (action β S a) (action β T a))
    (hq : ∀ a : Group3, a.1 = 1 → Invariant Q k (action β S a))
    (hx : ∀ a : Group3, a.1 = 1 → ∀ x, Same k (X (action β S a x)) (X x))
    (h : Prediction Q k r U V X u M η) :
    ∃ f : (↥T → A) → Direction, Prediction Q k r U V X f M η ∧
      (∀ a : Group3, a.1 = 1 → ∀ y, Same k (f (action β T a y)) (f y)) ∧
      (V.reference P p n n).mass k r f ≤ (V.reference P p n n).mass k r u := by
  let v (b : G) := u ∘ action β T (1,b)
  refine ⟨mixture v,mixture_prediction (fun b => ?_),?_,mixture_bound _ (fun b => ?_)⟩
  · exact prediction_turn (β (1,b)) (hc (1,b) rfl) (hq (1,b) rfl) (hx (1,b) rfl) h
  · intro a ha y
    unfold v
    rw [mixture_symmetric β u a ha y]
    exact fun _ _ => rfl
  · exact (mass_turn hp (a := (1,b)) rfl (hc (1,b) rfl) hh k r u).le

omit [Fintype A] in
theorem clipped {V : Word A n → Direction} (h : Axial.Fixed β k V) (H : ℝ) :
    Axial.Fixed β k (Relay.Truncate.cut k H ∘ V) := by
  intro a ha y
  simp only [Function.comp_apply,Relay.Truncate.cut,same_norm (h a ha y) 1]
  split
  · exact h a ha y
  exact fun _ _ => rfl

theorem centered {V : Word A n → Direction} (h : Axial.Fixed β k V)
    (hv : StatisticalMechanics.move p (box n) ⊆ S)
    (Q : Model (↥S → A)) (a : Group3) (ha : a.1 = 1) (x : ↥S → A) :
    Same k (Relay.center Q (V ∘ crop hv) (action β S a x))
      (Relay.center Q (V ∘ crop hv) x) :=
  Axial.center_swap Q (e := action β S a) (fun y => h a ha (crop hv y)) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
