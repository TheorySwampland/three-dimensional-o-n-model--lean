module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Critical Filter MeasureTheory NonGaussian Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Submodule ℝ E} {z : ℝ → E} {Y : ℝ → FieldLaw 2} {Q : FieldLaw 2}
    {b : ℝ → ℝ} {t₀ η β γ s₀ ℓ B C : ℝ}

/-- The finite observation at a true peak has one nonzero limit
throughout bounded translates. The subsequence can depend on the
original peak sequence. No information is imposed at other times. -/
def PeakReading (Y : ℝ → FieldLaw 2) (Q : FieldLaw 2) (b : ℝ → ℝ)
    (t₀ η γ : ℝ) (U : Submodule ℝ E) (z : ℝ → E) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
    (∀ n, exponential b t₀ η (s n) ≤ 2*b (s n)) →
    (∀ n, error γ (s n) ≤ b (s n)) → Tendsto (Y ∘ s) atTop (𝓝 Q) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v ∈ U, v ≠ 0 ∧
      ∀ u : ℕ → ℝ, (∃ R : ℝ, ∀ n, |u n| ≤ R) →
        Tendsto (fun n => (b (s (k n)))⁻¹ • z (s (k n) + u n)) atTop (𝓝 v)

/-- On high steps the original costs themselves normalize all fixed
mesh displacements to a common, nonzero response. -/
def MeshReading (l : Filter ℕ) (w ε : ℕ → ℝ) (U : Submodule ℝ E) (Z : ℕ → E) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop l → (∀ a, 2 * ε (n a) ≤ w (n a)) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v ∈ U, v ≠ 0 ∧
      ∀ j : ℤ, Tendsto (fun a => (w (n (k a)))⁻¹ • Z (Depth.move j (n (k a)))) atTop (𝓝 v)

theorem bounded_shift {s : ℕ → ℝ}
    {v : E} (h : ∀ u : ℕ → ℝ, (∃ R : ℝ, ∀ n, |u n| ≤ R) →
      Tendsto (fun n => (b (s n))⁻¹ • z (s n + u n)) atTop (𝓝 v))
    {t : ℕ → ℝ} {R : ℝ} (hr : 0 ≤ R) (ht : ∀ᶠ n in atTop, |t n - s n| ≤ R) :
    Tendsto (fun n => (b (s n))⁻¹ • z (t n)) atTop (𝓝 v) := by
  let u (n : ℕ) := if |t n - s n| ≤ R then t n - s n else 0
  have hu (n : ℕ) : |u n| ≤ R := by
    unfold u
    split
    · assumption
    rwa [abs_zero]
  refine (h u ⟨R,hu⟩).congr' ?_
  filter_upwards [ht] with n hn
  dsimp only [u]
  rw [ite_eq_left hn,add_comm (s n),sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
