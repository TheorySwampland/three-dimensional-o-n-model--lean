module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Invoice

/-! A single inserted mark and its ordinary normalization have the same physical charge at any permitted comparison depth. -/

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

theorem amount_of (a : Signal.Mark) (ha : Growth ν ξ C)
    (hM : 0 ≤ M) (hL : 1 ≤ L) (hZ : 1 ≤ Z)
    (hcap : Expense.exponent C M (2*Z) m ≤ p.cap)
    (hj : 1 ≤ j) (hJ : j ≤ J) (hd : a.2.1 ≤ width m * width m^j)
    (hv : Consistent U s n)
    (he : ∀ S, Profile.base ∘ Profile.test U s n (S := S) = mean v S)
    (hp : Estimate ν mark v U s n x k j L a.2.1 p.high M) :
    Cost.Value p J Z (Profile.base (Profile.test U s n (Leaf.pair K Y mark a)))
      (cash mark v a.2.1) (Leaf.normalizer K Y mark U s n x a) := by
  rw [divisor_eq hv]
  exact Cost.value_of ha hM hZ hL hcap hJ hj hp.distance hd hp.lower
    (measured_pair hv he K Y mark a) (divisor_zero he mark x a.2.1) hp.bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
