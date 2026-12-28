module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Mixture

/-! Simultaneous two-label limits for the angular mean, endpoint
and power average at arbitrary positive apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
  {S : ℝ → X → X} {m : X → ℝ} {M U : ℝ → ℝ → ℝ → ℝ}
  {B : ℝ} {b : ℕ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- A two-label limit for arbitrary real apertures tending to zero.
The inner mesh threshold may still depend on the fixed aperture. -/
def AtZero (Y : ℝ → X) (K : Set X) (S : ℝ → X → X) (m : X → ℝ)
    (M : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (t : ℕ → ℝ) (P : X), P ∈ K → Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
    ∀ A ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
      ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
        |M b (t i + x) (t i + y) - (m (S x P) + m (S y P)) / 2| < ε

theorem AtZero.pair (h : AtZero Y K S m M) (hb : Tendsto b atTop (𝓝[>] 0)) :
    PairLimit Y K S m (M ∘ b) :=
  fun t P hP ht hl A ε he => hb.eventually (h t P hP ht hl A ε he)

theorem AtZero.of_sequences
    (h : ∀ b : ℕ → ℝ, Tendsto b atTop (𝓝[>] 0) → PairLimit Y K S m (M ∘ b)) :
    AtZero Y K S m M := by
  intro t P hP ht hl A ε he
  by_contra hn
  obtain ⟨b, hb, hn'⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨k, hk⟩ := (h b hb t P hP ht hl A ε he).exists
  exact hn' k hk

/-- One mean table on one vanishing angle sequence fixes all three
observations on every real aperture approaching zero. -/
theorem Sector.joint (h : Sector M U B) (hi : Inner M ρ B)
    (hb : Tendsto b atTop (𝓝[>] 0)) (hm : PairLimit Y K S m (M ∘ b)) :
    AtZero Y K S m M ∧ AtZero Y K S m U ∧ AtZero Y K S m (mixture M ρ) :=
  ⟨AtZero.of_sequences fun _ hd t P hP ht hl =>
    h.change_aperture hb hd (hm t P hP ht hl),
   AtZero.of_sequences fun _ hd t P hP ht hl =>
    h.endpoint hb hd (hm t P hP ht hl),
   AtZero.of_sequences fun _ hd t P hP ht hl =>
    h.average hi ht hb hd (hm t P hP ht hl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
