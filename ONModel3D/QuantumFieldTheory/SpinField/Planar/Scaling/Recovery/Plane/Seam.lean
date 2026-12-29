module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Pieces

/-! Deleting the two horizontal seams changes the conditional prediction
of every bounded test with support between the stated heights by an
arbitrarily small squared cost on the original spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam

open Critical Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Gap.Report (Test)
open Hole.Seam.Geometry (base)
open Cell (information)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing} {u v : ℂ}
    {δ M ε : ℝ}

theorem remove (hν : IsFreeBoundaryState betaChi ν)
    (ha : Tendsto (fun i => (a i).val) atTop (𝓝 0))
    (huv : u.im ≤ v.im) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hbot : -(M-1) < u.im-δ) (htop : v.im+δ < M-1) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ (K : Finset Site) (F : SpinConfiguration 2 → ℝ),
      Test F 1 → DependsOn F (K : Set Site) →
      (∀ y ∈ K, u.im-δ/2 ≤ (a i).val*(y 2:ℝ) ∧ (a i).val*(y 2:ℝ) ≤ v.im+δ/2) →
      (∫ σ, (ν.toMeasure[F | information (Hole.Seam.lattice a u v δ M w i)] σ -
        ν.toMeasure[F | information (base (a i) u v δ M)] σ)^2 ∂ν.toMeasure) ≤ ε := by
  obtain ⟨b₂,hb₂,hend⟩ := endpoint_cost hν ha (d := δ/4) (ε := ε/20)
    (by positivity) (by positivity)
  let d := min (δ/8) (min (b₂/2) (min ((u.im-δ+(M-1))/4) ((M-1-(v.im+δ))/4)))
  have hd : 0 < d := by
    dsimp only [d]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by linarith only [hbot]) (by linarith only [htop])))
  have hdδ : d < δ/4 := (min_le_left ..).trans_lt (by linarith only [hδ])
  have hd₂ : 2*d ≤ b₂ := by
    have h : d ≤ b₂/2 := (min_le_right ..).trans (min_le_left ..)
    linarith only [h]
  have hd₃ : -(M-1)+2*d ≤ u.im-δ := by
    have h : d ≤ (u.im-δ+(M-1))/4 :=
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
    linarith only [h,hbot]
  have hd₄ : v.im+δ ≤ M-1-2*d := by
    have h : d ≤ (M-1-(v.im+δ))/4 :=
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
    linarith only [h,htop]
  obtain ⟨b₁,hb₁,hthin⟩ := thin_cost hν ha hM hd (ε := ε/20) (by positivity)
  have hb : 0 < min (b₁/2) (d/4) := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hb] with w hw
  have hw₁ : w ≤ d/4 := hw.2.le.trans (min_le_right ..)
  have hw₂ : 2*w ≤ b₁ := by
    have h := hw.2.le.trans (min_le_left (b₁/2) (d/4))
    linarith only [h]
  filter_upwards [hend,hthin] with i hiEnd hiThin K F hF hdep hK
  let S := base (a i) u v δ M
  let T := Hole.Seam.lattice a u v δ M w i \ S
  have hsub : S ⊆ Hole.Seam.lattice a u v δ M w i := by
    intro x hx
    obtain ⟨z,hz,h⟩ := hx
    exact ⟨z,Or.inl hz,h⟩
  have he : S ∪ T = Hole.Seam.lattice a u v δ M w i := Set.union_sdiff_cancel hsub
  rw [← he]
  apply full_of_finite hF
  intro J Q hJ hQ
  apply finite_cover hν huv hd hdδ hw₁ hd₃ hd₄ hw₂ hd₂ hε hiThin hiEnd hJ _ hK hF hdep
  intro x hx
  have hq := hQ hx
  rcases Hole.Seam.Geometry.lattice_subset a u v δ M w d i hq.1 with h|h
  · exact h.elim (fun h' => (hq.2 h').elim) Or.inl
  · exact Or.inr h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam
end
