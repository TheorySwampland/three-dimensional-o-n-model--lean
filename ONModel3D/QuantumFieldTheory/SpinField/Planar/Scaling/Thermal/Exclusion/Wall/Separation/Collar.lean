module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Scale

/-! Uniform comparison radii around every fixed physical annulus.
The cost depends only on the source bound and a fixed dilation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Pair} {d A t : ℝ}

private theorem inside {n : ℕ} (ht : 0 < t)
    (hr : 1 ≤ ⌊t/32 * (n : ℝ)⌋₊) :
    sites t n ⊆ box (128 * ⌊t/32 * (n : ℝ)⌋₊) \ box (8 * ⌊t/32 * (n : ℝ)⌋₊) := by
  let r := ⌊t/32 * (n : ℝ)⌋₊
  have h₀ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (r : ℝ) ≤ t/32 * n := Nat.floor_le (by positivity)
  have h₂ : t/32 * n < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  intro x hx
  obtain ⟨hl,hu⟩ := mem_sites.mp hx
  rw [Finset.mem_sdiff,Critical.mem_box_norm,Critical.mem_box_norm]
  push_cast
  change ‖x‖ ≤ 128 * (r : ℝ) ∧ ¬ ‖x‖ ≤ 8 * (r : ℝ)
  exact ⟨by linarith,by linarith⟩

theorem collar (h : SourceBounds l N P d A) (hn : Tendsto N l atTop) (ht : 0 < t) :
    ∀ᶠ i in l, ∃ r R : ℕ, 64*r ≤ R ∧
      sites t (N i) ⊆ box R \ box (8*r) ∧ Exclusion.Detection.Trim.Support (P i) r R ∧
      Exclusion.Detection.Trim.cost (P i) r R ≤ A^2 * (128:ℝ)^d := by
  let r := fun n : ℕ => ⌊t/32 * (n : ℝ)⌋₊
  have hp : 0 < t / 32 := by positivity
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 (t/32)) :=
    (tendsto_nat_floor_mul_div_atTop hp.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.band hn hp hr (by decide : 4 ≤ 128)] with i hi
  exact ⟨_,_,Nat.mul_le_mul_right _ (by decide : 64 ≤ 128),inside ht hi.1.positive,
    hi.1,by simpa using hi.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
