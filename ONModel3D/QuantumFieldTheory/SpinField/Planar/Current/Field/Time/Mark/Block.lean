module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Exchange

/-! On separated marks the auxiliary row is supplied by the original
block itself. Choose the order and the dyadic separation offset before
choosing any finite list of block scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open MeasureTheory NonGaussian
open Relative (block)
open Relative.Weak (State)
open Threshold (boxDensity)
open Twist.Row.Retain.Weak (Interior uniform)
open StatisticalMechanics.Susceptibility.Average (Rotor)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem turn (hν : IsFreeBoundaryState betaChi ν) (C : ℝ) (hC : 1 ≤ C) (m n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ j : ℕ, ∀ N : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
        (R : Rotor V E) (P : Site → V) {o : Site} {l : ℕ} {f M : ℝ},
        j ≤ l → n+(l+1) ≤ N →
        let D := block o (n+(l+1))
        let u := boxDensity ν (2^(n+(l+1)))
        Interior ν (State.ofGraph R.base 1 P) D δ →
        Row R P D C u f M →
        ∃ g : V → ℝ, 0 ≤ g ∧ (∑ z : ↥D, g (P z)) ≤ K * f * M ∧
          Average.Turn D P R ((2^l:ℕ):ℝ) m g f K u := by
  obtain ⟨c,hc,j,hj⟩ := Pad.lower hν m n
  obtain ⟨K,hK,hk⟩ := exchange C c hC hc m
  refine ⟨K,hK,j,fun N => ?_⟩
  let A := fun (l : ℕ) (δ : ℝ) => j ≤ l →
    ∀ {J : State} {o : Site} {X : List Site},
      Interior ν J (block o (n+(l+1))) δ → X.length ≤ m →
      (∀ x ∈ X, x ∈ block o (n+(l+1))) →
      X.Pairwise (fun x z => (2:ℝ)^l ≤ dist x z) →
      Pad.Bound J (block o (n+(l+1))) X (c * boxDensity ν (2^(n+(l+1))))
  have ha (l : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → A l δ := by
    by_cases hl : j ≤ l
    · obtain ⟨ε,he,h⟩ := hj l hl
      exact ⟨ε,he,fun {_} hd hd' _ => h hd hd'⟩
    exact ⟨1,zero_lt_one,fun {_} _ _ he => False.elim (hl he)⟩
  obtain ⟨δ₀,h₀,hδ⟩ := uniform N A ha
  refine ⟨δ₀,h₀,?_⟩
  intro δ hd hd' V E _ _ _ R P o l f M hl hN D u hi hr
  obtain ⟨g,hg,hs,ht⟩ := hk R P D hr.nonempty hr.density hr.field hr.price hr.small
    hr.magnet hr.lower hr.upper hr.site hr.erased
  refine ⟨g,hg,hs,?_⟩
  intro X Y t hx hm hy hn hp
  apply ht X Y t hx hm hy hn
  apply hδ hd hd' l (by omega) hl hi hm hx
  simpa only [Nat.cast_pow,Nat.cast_two] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
