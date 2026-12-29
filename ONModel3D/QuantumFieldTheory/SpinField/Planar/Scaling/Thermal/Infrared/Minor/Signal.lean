module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Definition

/-! Fix the limiting amplitude directly in the physical field. The
first-moment comparison at the current wall gives compactness before
choosing meshes for the detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction Filter
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {P : FieldLaw 2}
  {S r z : ℕ → ℝ} {D p x : ℝ} {v φ : ℕ → ℕ}

theorem select (hS : Tendsto S atTop atTop) (hx : Shrinks (wallCost L G H) p r S z)
    (hD : 0 < D) (hc : ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      0 ≤ covariance P G H A r s ∧ covariance P G H A r s ≤ D * wallCost L G H r s) :
    ∃ (x : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun i => z (φ i) * covariance P G H A (r (φ i)) (S (φ i))) atTop (𝓝 x) := by
  have hi : ∀ᶠ i in atTop, z i * covariance P G H A (r i) (S i) ∈ Set.Icc 0 (D*2) := by
    filter_upwards [Magnify.small_radius hS hx.inner hx.support 0,hx.walls 0 2 (by simp)]
      with i hu hv
    simp only [pow_zero,inv_one,one_mul] at hu hv
    obtain ⟨hn,hm⟩ := hc _ (hx.inner i) _ hu.2
    refine ⟨mul_nonneg (hx.positive i).le hn,?_⟩
    refine (mul_le_mul_of_nonneg_left hm (hx.positive i).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv.le hD.le
  obtain ⟨x,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hi.frequently
  exact ⟨x,φ,hφ,ht⟩

theorem signal (hd : Diagonal L P G H A r S z p v) (hφ : Tendsto φ atTop atTop)
    (hx : Tendsto (fun i => z (φ i) * covariance P G H A (r (φ i)) (S (φ i))) atTop (𝓝 x)) :
    Tendsto (measured (L ∘ v ∘ φ) G H A (r ∘ φ) (S ∘ φ) (z ∘ φ) 1) atTop (𝓝 x) := by
  change Tendsto (fun i => z (φ i) * covariance (L (v (φ i))).field G H A (r (φ i))
    (1 * S (φ i))) atTop (𝓝 x)
  simpa only [Function.comp_def,one_mul,sub_add_cancel,zero_add]
    using! (hd.here.comp hφ).add hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
