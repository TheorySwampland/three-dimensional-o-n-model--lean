module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Finite

/-! The finite jet is priced by the sum of the actual weighted
moments of its coefficients. Path growth retains one such price
and a common scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical Reference Finset
open Reference.Action Reference.Action.Series
open Meet.Reading.Orbit
open Letter.Packet.Field
open Letter.Period.Local.Control (Bound size_mono)
open LocalTest (regular)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ}

def amount (v : Model Q Δ m A) (M k p : ℕ) (x : Series (Fin r) (regular v.fixed)) : ℝ :=
  ∑ c ∈ Jet.box (Fin r) M, Moment.size v.fixed k p (term c x).val

def Priced (v : Model Q Δ m A) (M : ℕ) (F : Series (Fin r) (regular v.fixed) → ℝ) : Prop :=
  ∃ k p : ℕ, 2 ≤ p ∧ ∃ C ≥ (0:ℝ), ∀ x, F x ≤ C * amount v M k p x

def Growth (v : Model Q Δ m A) (M : ℕ) (θ : ℝ)
    (P : Site → ℕ → Series (Fin r) (regular v.fixed) → Prop)
    (F : Site → ℕ → Series (Fin r) (regular v.fixed) → ℝ) : Prop :=
  ∃ N : ℕ, ∃ G : Series (Fin r) (regular v.fixed) → ℝ,
    Priced v M G ∧ (∀ x, 0 ≤ G x) ∧
      ∀ z t x, P z t x → F z t x ≤ (t+1:ℝ)^N * θ^t * G x

variable {v : Model Q Δ m A} {M : ℕ}

local notation "Test" => Series (Fin r) (regular v.fixed)

theorem amount_nonneg (k p : ℕ) (x : Test) : 0 ≤ amount v M k p x :=
  sum_nonneg fun _ _ => Moment.size_nonneg ..

theorem amount_mono {k l p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hkl : k ≤ l)
    (x : Test) : amount v M k p x ≤ amount v M l q x :=
  sum_le_sum fun c _ => size_mono hp hpq hkl (term c x)

theorem amount_term_le {c : Fin r →₀ ℕ} (hc : c ∈ Jet.box (Fin r) M) (k p : ℕ) (x : Test) :
    Moment.size v.fixed k p (term c x).val ≤ amount v M k p x :=
  single_le_sum (f := fun j => Moment.size v.fixed k p (term j x).val)
    (fun _ _ => Moment.size_nonneg ..) hc


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
