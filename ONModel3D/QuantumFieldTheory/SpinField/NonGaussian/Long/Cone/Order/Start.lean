module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Below

/-! Inputs along a sequence of media. The local readings have product limits, and a start weight has bounded readings, vanishing local loss, and no marked time on small sets chosen after a prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} (𝒰 : Filter ι) (M : ι → Medium)

/-- Every window of the list lies in the ball of radius ρ. -/
def Windows (l : List (Space → ℝ)) (ρ : ℝ) : Prop := ∀ φ ∈ l, Window φ ρ

/-- The local legs and marks in the initial radii have the limits of the potential G and of one mark
of strength α, in the mean over the ball. -/
structure Flat (G : Space → ℝ) (α ρ : ℝ) : Prop where
  count : ∃ C : ℝ, ∀ᶠ i in 𝒰, (((M i).within ρ).card : ℝ) ≤ C * (M i).volume
  riemann : ∀ w, Window w ρ →
    Tendsto (fun i => (∑ y, w ((M i).place y)) / (M i).volume) 𝒰 (𝓝 (∫ x, w x))
  flat : ∀ f h, Window f ρ → Window h ρ →
    Tendsto (fun i => (M i).drift G α ρ f h (M i).q) 𝒰 (𝓝 0)

/-- The marked time on the paths from σ to τ is not carried by small sets fixed before the path, and
not by the sites whose local readings are lost to a prefix. The second time is weighted with the loss
at the later mark, after a prefix with at least one mark. -/
structure Calm (ρ : ℝ) (σ τ : ∀ i, (M i).I → ℝ≥0∞) : Prop where
  fixed : ∀ l φ, Windows l ρ → Window φ ρ → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ i in 𝒰,
    ∀ T : Set (M i).I, (∀ y ∈ T, ‖(M i).place y‖ ≤ ρ) → (M i).size T ≤ δ →
      load (M i).graph (σ i) (l.map (M i).mark ++ [T.indicator ((M i).mark φ)]) (τ i) (M i).q ≤ ε
  faded : ∀ l w φ f h, Windows l ρ → Window w ρ → Window φ ρ → Window f ρ → Window h ρ →
    Tendsto (fun i => mass (M i).graph (σ i) ((l ++ [w]).map (M i).mark)
      ((M i).fade φ f h (τ i)) (M i).q) 𝒰 (𝓝 0)

/-- The ways from the start weight σ to the terminal weight τ are calm and all loads are bounded. -/
structure Way (ρ : ℝ) (σ τ : ∀ i, (M i).I → ℝ≥0∞) : Prop extends Calm 𝒰 M ρ σ τ where
  bounded : ∀ l, Windows l ρ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in 𝒰,
    load (M i).graph (σ i) (l.map (M i).mark) (τ i) (M i).q ≤ C

/-- A start weight with a way to every window and back. The far end of a way may be any larger weight,
for example one common terminal weight for all windows. -/
structure Start (ρ : ℝ) (σ : ∀ i, (M i).I → ℝ≥0∞) : Prop where
  ahead : ∀ f, Window f ρ → ∃ τ : ∀ i, (M i).I → ℝ≥0∞, Way 𝒰 M ρ σ τ ∧
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i y, (M i).raw f y ≤ C * τ i y
  behind : ∀ f, Window f ρ → ∃ τ : ∀ i, (M i).I → ℝ≥0∞, Way 𝒰 M ρ (fun i => (M i).raw f) τ ∧
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i y, σ i y ≤ C * τ i y

variable {𝒰 M} {G f h k κ φ : Space → ℝ} {α ρ : ℝ} {l m : List (Space → ℝ)}
  {σ τ : ∀ i, (M i).I → ℝ≥0∞}

theorem Windows.append (hl : Windows l ρ) (hm : Windows m ρ) : Windows (l ++ m) ρ := by
  intro φ hφ
  rcases List.mem_append.mp hφ with h | h
  exacts [hl φ h,hm φ h]

theorem Windows.reverse (hl : Windows l ρ) : Windows l.reverse ρ :=
  fun φ hφ => hl φ (List.mem_reverse.mp hφ)

theorem Windows.perm (hl : Windows l ρ) (h : m.Perm l) : Windows m ρ :=
  fun φ hφ => hl φ (h.mem_iff.mp hφ)

theorem Windows.single (hφ : Window φ ρ) : Windows [φ] ρ := fun ψ h => by
  rwa [List.mem_singleton.mp h]

theorem Windows.nil : Windows [] ρ := fun _ h => absurd h List.not_mem_nil

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
