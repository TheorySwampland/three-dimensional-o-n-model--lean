module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Quick.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Total

/-! Sum the two fully measured menus with the original coefficients.
Only the total weight and the maximal retained length enter the
price. The stopping index may be zero. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Quick

open Critical Finset WordJet PowerSeries Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (Model StableLaw report)
open Recovery.Letter (Sensor)
open Relay.Layout (Readout mark batch)
open Real (exp)
open scoped Classical

attribute [local instance] Panel.finite

variable {A X κ : Type} [Fintype A] [Nonempty A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i D L k l s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {δ σ χ D₀ H A₂ τ Z M η : ℝ}
    {Q : Model (↥(Layout.domain m j) → A)}
    {E : ℤ → Expansion ℕ A X} {x : X} {lab : Fin 2 → A → ℝ}
    {g₁ g₀ : Readout A ℝ m N j ρ} {f₁ f₀ : Readout A Direction m N j ρ}
    {hp : ‖p‖ ≤ width m}
    (h : Layout.Context K N j B n p R ρ F b δ r) (hi : i ≤ n) (z : κ)
    (u : Relay.Positive.Terminal h hi hp Q lab E s x k 0 σ χ D₀ H A₂ τ g₁ g₀ f₁ f₀)

include u

local notation "v" => Layout.level F.ratio r i
local notation "a" => Arm.test σ k j

set_option maxHeartbeats 900000 in
theorem bound (hr : Relay.Positive.Scale m j v) (hD : 1 ≤ D₀) (hσ : 0 < σ)
    (hc : 0 ≤ χ) (hh : χ ≤ 1) (hb : ∀ t, (b.scheme t).Bounded l Z)
    (hd : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k a χ η Q) (hη : 0 ≤ η) (α : Sensor A 0 L)
    (f : (h.plan.panel h.interior α i).I → Direction) (hM : 0 ≤ M)
    (hf : ∀ y, testNorm k a (f y) ≤ M) :
    let Y := h.plan.panel h.interior α i
    let O := (h.outside hi f₁ g₁ z).value - (h.outside hi f₀ g₀ z).value
    testNorm k a (Q.law (O * report Y.kernel f)) ≤ price l Z D₀ * (exp (-τ*j)+η)*M := by
  intro Y O
  have hdif (U V : (↥(Layout.domain m j) → A) → Direction) :
      Q.law (U - V) = Q.law U - Q.law V := by
    simp only [Model.law,Pi.sub_apply,mul_sub,sum_sub_distrib]
  obtain ⟨hl,hw⟩ := Layout.length_rear hb z
  have he : 0 ≤ rate l D₀ * (exp (-τ*j)+η)*M :=
    mul_nonneg (mul_nonneg (rate_nonneg ..) (add_nonneg (Real.exp_pos _).le hη)) hM
  have hu := Compare.combine_sub (Q := Q) (c := Compare.weight b z) (X := report Y.kernel f)
    (F := fun w => report (h.rear hi z w).read (batch p b.unit v f₁ w.val.val w.val.val.outer))
    (G := fun w => report (h.rear hi z w).read (batch p b.unit v f₀ w.val.val w.val.val.outer))
    (hw.trans (le_abs_self Z)) he
    (fun w => letter h hi z u w (hl w) hr hD hσ hc hh hd hs hη α f hM hf)
  unfold O
  rw [sub_mul,hdif,price,mul_assoc |Z|,mul_assoc |Z|]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Quick
