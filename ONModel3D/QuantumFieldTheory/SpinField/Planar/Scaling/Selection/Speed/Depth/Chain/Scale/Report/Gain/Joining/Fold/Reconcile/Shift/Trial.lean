module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Row

/-! Use the same measured sign and both calibrated reference prices for every child position. These choices precede the common parent vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet WordJet Real Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open TreeJet.Layout (diameter outer)
open Relay.Positive (divisor)
open Survey (extentBox)
open Exchange.Lift (read at_site)
open Exchange.Cost (Rate)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s n₀ k P : ℕ} {ρ : Spacing} {a b : Signal.Mark}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {p : Rate k}

local notation "S" => box (extentBox m j)
local notation "t" => (-(j:ℤ))

open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Mixing (mean)
open Relay.Positive (Row Terms divisor_zero cash trial)
open Exchange.Assembly (Sign)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : State} {α C H M Z e B D ε χ : ℝ} {N L : ℕ}
    {β : Group3 →* Equiv.Perm A}
    {q₁ q₀ : Letters A} {w : Expense.Price ν m p.high}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4800 in
theorem calibrated (hc : Meet.Mixing.Interior K) (hb : Baseline U s t) (hq : Baseline U s (t+1))
    (hu : Consistent U s t) (hu' : Consistent U s (t+1))
    (he : ∀ T, Profile.base ∘ Profile.test U s t («S» := T) = mean q₁ T)
    (he' : ∀ T, Profile.base ∘ Profile.test U s (t+1) («S» := T) = mean q₀ T)
    (ha : Growth ν α C) (hM : 0 ≤ M) (hH : 0 < H) (hrel : Exchange.Cost.Relative ν H)
    (hm : Expense.Marked β lab) (hZ : 1 ≤ Z) (hz : ∀ i z, |lab i z| ≤ Z)
    (hcap : Expense.exponent C M (2*Z) m ≤ p.cap)
    (ht : Terms p j P Z (Exchange.Cost.ratio C H M ρ) e B D ε χ)
    (hproj : Exchange.Window.Project hc β p w Z e j) (hl : w.Late j Z)
    (hw : Row hc β p w lab hb x q₁ q₀ N L n₀ M) (hs : Bundle.Small p P j) :
    Calibrated hc hb lab x p n₀ P ρ := by
  refine ⟨ht.budget.late,hs,hw.small.light,?_⟩
  intro a b u v
  have h₀ : n₀ ≤ b.2.1 := v.length.symm ▸ u.raised
  have h₁ : Relay.Positive.Distance m (j-1) b.2.1 := by rw [v.length]; exact u.parent
  let z := u.at_parent v
  have hsign : Sign K (table hb S x) lab b.2.1
      (divisor lab U s t x a.2.1) (divisor lab U s (t+1) x b.2.1) :=
    hw.signed (a := b.2.1) (b := a.2.1) h₀ z.distance.lower z.distance.upper
      (divisor_zero he' lab x b.2.1) (divisor_zero he lab x a.2.1)
  have h₂ := trial (a := b) (b := a) (ρ := ρ) (p := p) (w := w) (G := True)
    (U := U) (K := K) (lab := lab) (s := s) (n := t) (x := x) (j := j)
    (v := q₁) (v' := q₀) (β := β) (L := L) (M := M) (Z := Z) (P := P)
    z hc hb hq hu hu' he he' h₁.upper ha hM hH hrel hm hZ hz hcap ht hproj hl
    hw.stage hw.small hsign (hw.parent _ h₀ h₁) (hw.child _ u.fine u.child)
    (fun _ => u.scale) (fun _ => Layout.report m j (diameter ρ a) a.1) a.2.2
  unfold test previous
  rw [v.color]
  exact h₂.joint trivial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
