module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Sign

/-! Gather the two sensors at the same observation time. The parent
is taken at the preceding depth and is precisely the one-step output
of the chosen child. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Filter Finset Real Critical Reference TreeJet Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Recovery.Layer.Band.Tree (combine one)
open Exchange.Cost (Rate)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N k s j L n₀ : ℕ} {K : Channel (width m) A}
    {U : ℤ → Expansion ℕ A X} {x : X}
    {ν : State} {β : Group3 →* Equiv.Perm A} {t : Rate k}

structure Row (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (t : Rate k) (w : Expense.Price ν m t.high) (lab : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (x : X) (q₁ q₀ : Letters A)
    (N L n₀ : ℕ) (M : ℝ) : Prop where
  stage : Expense.Stage w hc β j k L (t.r j) (t.τ j) (table hb (box (Survey.extentBox m j)) x)
  small : Exchange.Window.Resources K t j hb x
  transfer : Transferable K (TreeJet.Layout.budget m N) j k (t.s j) (Wedge.tolerance k) (t.τ j)
    (table hb (Layout.domain m j) x)
  stable : StableLaw K (TreeJet.Layout.budget m N) j k (t.s j) (Wedge.tolerance k) (t.τ j)
    (table hb (Layout.domain m j) x)
  child : ∀ n ≥ n₀, Distance m j n →
    Estimate ν lab q₁ U s (-(j:ℤ)) x k j L n t.high M
  parent : ∀ n ≥ n₀, Distance m (j-1) n →
    Estimate ν lab q₀ U s (-(j:ℤ)+1) x k (j-1) (combine m L) n t.high M
  signed : Signed K (table hb (box (Survey.extentBox m j)) x) lab q₁ q₀ n₀

section

variable {A₀ : Type} [Fintype A₀] [MeasurableSpace A₀] [MeasurableSingletonClass A₀]
    {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ M : ℝ} {L₀ n₁ : ℕ}
    {K₀ : Channel (width m) (A₀ × Tag.Bits)} {hc : Meet.Mixing.Interior K₀}
    {γ : Group3 →* Equiv.Perm (A₀ × Tag.Bits)}
    {U₀ : ℤ → Expansion ℕ (A₀ × Tag.Bits) X}
    {w : Expense.Price ν m t.high}
    {P : Sensor (A₀ × Tag.Bits) 0 L} {P' : Sensor (A₀ × Tag.Bits) 0 (combine m L)}
    {q₁ q₀ : Letters (A₀ × Tag.Bits)}

local notation "lab" => fun i (z : A₀ × Tag.Bits) => ζ*Tag.mark i z
local notation "S" => box (Survey.extentBox m j)

set_option maxHeartbeats 1600000 in
theorem row (h : Access hc γ U₀ t w N s j) (hb : Baseline U₀ s (-(j:ℤ)))
    (he : Profile.base ∘ Profile.test U₀ s (-(j:ℤ)) («S» := S) = Meet.Mixing.mean q₁ S)
    (hx : ‖x‖ ≤ 1) (hj : 1 ≤ j)
    (h₁ : Priced ν ψ e ξ τ ζ γ U₀ q₁ m L₀ n₁ k t.high M s j)
    (h₀ : Priced ν ψ e ξ τ ζ γ U₀ q₀ m L₀ n₁ k t.high M s (j-1))
    (hL₀ : 1 ≤ L₀) (hL : L₀ ≤ L) (hn : n₁ ≤ n₀)
    (hp : Exchange.Reads ν ψ e ξ τ γ P q₁) (hp' : Exchange.Reads ν ψ e ξ τ γ P' q₀)
    (hs : Measured P ν (table hb S x) →
      Signed K₀ (table hb S x) lab q₁ q₀ n₀) :
    Row hc γ t w lab hb x q₁ q₀ N L n₀ M := by
  have hm := Expense.table_measured hb x he hp.draw
  refine ⟨h.stage hb x hx L (hL₀.trans hL) P hp.covariant hm,h.survey hb x hx,
    h.transfer hb x hx,h.stable hb x hx,
    fun n hh => h₁ L hL P hp x hx n (hn.trans hh),?_,hs hm⟩
  intro n hh hd
  have hw := h₀ _ (hL.trans (Nat.le_add_left ..)) P' hp' x hx n (hn.trans hh) hd
  rwa [show -((j-1:ℕ):ℤ) = -(j:ℤ)+1 by omega] at hw

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
