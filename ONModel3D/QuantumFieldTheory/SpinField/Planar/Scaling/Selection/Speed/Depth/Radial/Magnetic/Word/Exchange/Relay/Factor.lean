module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Original

/-! Price both true inverse roots for the shifted terminal template. The common intermediate radius controls their physical lengths before the outer measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay

open Critical Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Magnetic.Word.Fold.Relay.Positive (Estimate Range cash divisor divisor_eq measured_pair divisor_zero)
open Meet.Mixing (mean)
open Layout (diameter)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m j J k s L : ℕ} {n : ℤ} {x : X}
    {C ξ M Z H : ℝ} {ρ : Spacing}
    {U : ℤ → Expansion ℕ A X} {v v' : Letters A} {mark : Fin 2 → A → ℝ}
    {a b : Signal.Mark} {p : Cost.Rate k}
    (K : Channel (width m) A) (Y Y' : Signal.Mark → ℕ × Finset Site)

local notation "j₁" => (j+1:ℕ)
local notation "d" => diameter ρ b
local notation "u" => Leaf.normalizer K Y mark U s (n+1) x a
local notation "u'" => Leaf.normalizer K Y' mark U s n x b
local notation "D" => Cost.ratio C H M ρ

set_option maxHeartbeats 1600000 in
theorem factors (z : Location m j₁ d a b) (hR : a.2.1 ≤ width m * width m^j)
    (ha : Growth ν ξ C) (hM : 0 ≤ M) (hL : 1 ≤ L) (hZ : 1 ≤ Z)
    (hH : 0 < H) (hrel : Cost.Relative ν H)
    (hcap : Expense.exponent C M (2*Z) m ≤ p.cap)
    (hLate : p.Late j₁)
    (hcost : exp (2*p.high*(j₁:ℝ))*D ≤ p.B j₁)
    (hv : Consistent U s n) (hv' : Consistent U s (n+1))
    (he : ∀ S, Profile.base ∘ Profile.test U s n (S := S) = mean v S)
    (he' : ∀ S, Profile.base ∘ Profile.test U s (n+1) (S := S) = mean v' S)
    (hp : Estimate ν mark v' U s (n+1) x k j (combine m L) a.2.1 p.high M)
    (hp' : Estimate ν mark v U s n x k j₁ L b.2.1 p.high M) :
    Cost.Value p j₁ Z (Profile.base (Profile.test U s (n+1) (Leaf.pair K Y mark a)))
      (cash mark v' a.2.1) u ∧
    Cost.Value p j₁ Z (Profile.base (Profile.test U s n (Leaf.pair K Y' mark b)))
      (cash mark v b.2.1) u' ∧
    Projection.Factor ν hLate.bounds L d j₁ p.high Z p.power D u ∧
    Projection.Factor ν hLate.bounds L d j₁ p.high Z p.power D u' := by
  have hj : 1 ≤ j := by have := z.place.large; have := z.place.room.base; omega
  have hd : 0 < d := lt_of_lt_of_le (by decide) z.place.room.minimum
  have hr := Cost.ratio_upper (ρ := ρ) (a := b) hd
  have hv₀ := amount_of K Y a ha hM (hL.trans (Nat.le_add_left ..)) hZ hcap hj
    (Nat.le_succ _) hR hv' he' hp
  have hv₁ := amount_of K Y' b ha hM hL hZ hcap z.place.positive le_rfl z.size hv he hp'
  refine ⟨hv₀,hv₁,hLate.factor hcost hv₀ ?_,hLate.factor hcost hv₁ ?_⟩
  · exact Cost.parent ha hH hrel hM hL hd z.distance hp.distance hr hp.lower
      (apply_nonneg ..) hv₀.size
  exact Cost.child ha hH hrel hM hL hd z.distance.wide hr hp'.lower
    (apply_nonneg ..) hv₁.size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
