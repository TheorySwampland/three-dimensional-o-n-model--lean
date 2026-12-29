module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Reference

/-! Measure just the two entries of the reference row at the given
endpoint. Its own radial error suffices for their joint limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction hiding radius
open Filter
open scoped Topology

open Mode (power radius stages_iff sample_limit)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {P Q : FieldLaw 2}
  {S : ℕ → ℝ} {η Δ e α a D : ℝ}

structure Reference (R : Row) (G : ℝ → ℝ) (H A : Dipole) (y e a : ℝ)
    (k : ℕ) (δ : ℝ) : Prop where
  main : |power e k * covariance R.field G H A y (2^k*y) - a| ≤ δ
  next : |power e k * covariance R.field G H A y (2*(2^k*y)) - (2:ℝ)^(-e)*a| ≤ δ

theorem reference (ho : Reheat.Orbit P G η) (hS : Tendsto S atTop atTop)
    (hq : HasFieldLimit atTop (zoom P G ∘ S) Q) (hΔ : Scales Q Δ)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P) (h : Radial Q H A Δ e α a 1 D)
    (hα : 0 < α) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      Reference (L n) G H A (radius (j+k) (S i)) e a k δ := by
  have hf := sample_limit ho hS hq hΔ hl h hα j tendsto_id
  have hg := (sample_limit ho hS hq hΔ hl h hα j
    (show Tendsto (fun k : ℕ => k+1) atTop atTop from
      tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id)).const_mul ((2:ℝ)^(-e))
  let y (p : Mode.Stage) := radius (j+p.1) (S p.2.1)
  refine (stages_iff (f := fun p => Reference (L p.2.2) G H A (y p) e a p.1 δ)).mp ?_
  filter_upwards [Metric.tendsto_nhds.mp hf _ hδ,Metric.tendsto_nhds.mp hg _ hδ]
    with p h₁ h₂
  simp only [Real.dist_eq,Mode.sample,id_eq] at h₁ h₂
  rw [Mode.next,pow_succ' (2:ℝ),mul_assoc] at h₂
  exact ⟨h₁.le,h₂.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
