module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Price

/-! The two local field inputs for the first-arrival clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (response response_nonneg pairResponse pairResponse_nonneg)
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open Scaling.Thermal.Length
open Twist.Row
open Twist.Row.Jump (tile mem_tile tile_card tile_size)
open scoped ENNReal

variable {t s : ℕ} {z : Site} {C K U ρ : ℝ}
open Filter
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian.Relative (block duration)
open Scaling.Thermal.Length.Weak (level level_pos level_sq ghost)
open NonGaussian.Bridge.Prediction (mem_region)

variable {L : ℕ} {P : Side} {o : Cube P} {q : Cube P → ℝ} {F e H : ℝ}
variable {S : Finset (Cube P)} {h u f : ℝ}

def ExchangeAt : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)
    {q : I → ℝ} {u : ℝ}, 0 ≤ q → q ≤ 1 → 0 < u → u ≤ 1 →
    ∀ x z i : I, q i = 1 → q z = 1 →
    let W := ghost G S hh
    let Q := Source.table q u
    let m := fun j => NonGaussian.Bridge.response W Q (some j) none
    (NonGaussian.Bridge.response G q i z - m i * m z / u) * point W Q (some x) none (some i) ≤
      8 * (m i * pairResponse G q x z i +
        NonGaussian.Bridge.response G q x i * point W Q (some z) none (some i))

def AverageAt (ρ F : ℝ) : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∃ L : ℕ, 12 ≤ L ∧ ∀ j : ℕ,
    let t : ℕ := 2^j
    NonGaussian.Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F t →
    ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (S : Finset (Cube P))
      (q : Cube P → ℝ) (h : ℝ) (hh : 0 ≤ h) (u : ℝ), 0 < u → u ≤ 1 →
      ∀ f : ℝ, 0 < f →
      Fresh (ball (L*t) (Region.place o z)) q →
      Disjoint S (ball (L*t) (Region.place o z)) →
      f ≤ ε * level betaChi t * Real.sqrt u →
      let W := ghost (Region.graph P) S hh
      let Q := Source.table q u
      let p := Region.place o
      (∀ i ∈ tile t z, NonGaussian.Bridge.response W Q (some (p i)) none ≤ f) →
      (∑ i ∈ tile t z, ∑ j ∈ tile t z, point W Q (some (p j)) none (some (p i))) ≤
        A * f * ((tile t z).card:ℝ) * (t:ℝ)^3 * amplitude (XY.freeState betaChi) t

theorem table_le {I : Type} {q : I → ℝ} {u : ℝ} (hq : q ≤ 1) (hu : u ≤ 1) :
    Source.table q u ≤ 1 := by
  rintro (_|i)
  · exact hu
  exact hq i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
end
