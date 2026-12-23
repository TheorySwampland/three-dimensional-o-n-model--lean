module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TimedSlab

/-! The mass of the outer marks is finite, and in all large boxes the sum over all paths is asymptotically at most this mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap walk_nonneg weigh_nonneg)
open Marks (powerTime dose ensemble dose_nonneg dose_cont ensemble_integrable ensemble_bound)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ ψ b : Point 2 → ℝ} {y z : Point 2}

theorem Spread.enlarge {r' : ℝ} (h : Spread r φ) (hr : r ≤ r') : Spread r' φ := ⟨h.continuous,h.nonneg,fun X hX => (h.inside X hX).trans hr⟩

variable (W : World ν η U v)
include W

theorem tail_test (hπ : Spread r π) (hf : Far δ π ψ) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) :
    ∀ φ χ δ', Spread r φ → Spread r χ → (∀ X, φ X ≠ 0 → ψ X ≠ 0) → (∀ X, χ X ≠ 0 → ψ X ≠ 0) →
      Far δ' φ χ → 0 < δ' → double φ χ (slab ν U v t b π) = ENNReal.ofReal (∫ y, φ y*(splitMass ν U v π χ b b y/16)) ∧
        0 ≤ ∫ y, φ y*(splitMass ν U v π χ b b y/16) ∧ ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
          Tendsto (fun i => kernelSum (Λ i) (v i) (tailKernel ν b π (Λ i) (v i)) φ χ) U
            (𝓝 (∫ y, φ y*(splitMass ν U v π χ b b y/16))) := fun φ χ δ' hφ hχ sφ sχ hfc hδ' => by
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  have h₁ : Far (min δ δ') π φ := fun X Y hX hY => (min_le_left ..).trans (hf X Y hX (sφ Y hY))
  have h₂ : Far (min δ δ') π χ := fun X Y hX hY => (min_le_left ..).trans (hf X Y hX (sχ Y hY))
  have h₃ : Far (min δ δ') φ χ := fun X Y hX hY => (min_le_right ..).trans (hfc X Y hX hY)
  obtain ⟨k₁,k₂⟩ := slab_value W hπ hφ hχ h₁ h₂ h₃ hb hr hm
  obtain ⟨Λ₀,h⟩ := split_limits W hφ hπ hχ h₁.symm h₃ h₂ hb hr hm
  exact ⟨k₁,k₂,Λ₀,fun Λ hΛ => (h Λ hΛ).congr fun i => by rw [← tail_kernel_eq,tail_eq]⟩

/-- The sum of three marks is bounded by moments of the times in the two windows. -/
theorem tail_time (hπ : Spread r π) (hψ : Spread r ψ) (hb : Leg t b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U, ∀ᶠ Λ in atTop,
    tailSum Λ ν (v i) π b ψ ψ b ≤ C := by
  have hν := W.joint.free
  obtain ⟨M,L,hB⟩ := hb.bump
  obtain ⟨C₁,k₁,h₁⟩ := time_bound W hb.bump hπ.bump 2
  obtain ⟨C₂,k₂,h₂⟩ := time_bound W hb.bump hψ.bump 4
  refine ⟨C₁+C₂,add_nonneg k₁ k₂,?_⟩
  filter_upwards [h₁,h₂] with i h₁ h₂
  filter_upwards [h₁,h₂] with Λ h₁ h₂
  have hU := markUnit_pos hν (v i)
  have hw : 0 ≤ inside Λ (leg ν (v i) b) := fun x => leg_nonneg hν hB x.val
  have m₀ {φ : Point 2 → ℝ} (hφ : Spread r φ) : 0 ≤ inside Λ (mark ν (v i) φ) := fun x => div_nonneg (hφ.nonneg _) hU.le
  have hint (f : (↥Λ → ℝ) → ℝ) (hf : Continuous f) := ensemble_integrable (freeGraph betaChi_pos.le Λ) hw 1 hf
  have cA := dose_cont (inside Λ (mark ν (v i) π)) 1
  have cD := dose_cont (inside Λ (mark ν (v i) ψ)) 1
  rw [tail_eq]
  refine (arms_spend (m₀ hψ) (m₀ hπ) hw (m₀ hψ)).trans (le_trans ?_ (add_le_add h₁ h₂))
  have i₁ := hint _ (cA.pow 2)
  have i₂ := hint _ (cD.pow 4)
  rw [powerTime,powerTime]
  refine (integral_mono (hint _ (cD.mul (cA.mul cD))) (i₁.add i₂) fun ρ => ?_).trans_eq (integral_add i₁ i₂)
  simp only [Pi.add_apply,Pi.pow_apply,Pi.mul_apply]
  generalize dose (inside Λ (mark ν (v i) π)) 1 ρ = A
  generalize dose (inside Λ (mark ν (v i) ψ)) 1 ρ = D
  nlinarith only [sq_nonneg (A-D^2),sq_nonneg A,sq_nonneg (D^2)]

/-- The mass of the outer marks is finite. -/
theorem tail_finite (hπ : Spread r π) (hψ : Spread r ψ) (hf : Far δ π ψ) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) :
    double ψ ψ (slab ν U v t b π) ≠ ⊤ := by
  obtain ⟨L,hL⟩ := exists_nat_ge r
  obtain ⟨C,_,hC⟩ := tail_time W hπ hψ hb
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((double_bound_on W.joint.grows (slab_measurable W hπ.continuous hb)
    (tailKernel ν b π) (tail_kernel_nonneg W.joint.free hπ.nonneg hb) hψ (tail_test W hπ hf hb hr hδ) hL).1 C ?_)
  exact hC.mono fun i hi => hi.mono fun Λ h => by rwa [← tail_kernel_eq]

/-- In all large boxes the sum over all paths is at most the mass of the outer marks. -/
theorem tail_upper (hπ : Spread r π) (hψ : Spread r ψ) (hf : Far δ π ψ) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) : ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
      ∀ᶠ i in U, tailSum (Λ i) ν (v i) π b ψ ψ b ≤ (double ψ ψ (slab ν U v t b π)).toReal+ε := by
  obtain ⟨L,hL⟩ := exists_nat_ge r
  obtain ⟨j,hj⟩ := close_cells W hπ hψ hb hL (half_pos hε)
  obtain ⟨Ω,hΩ⟩ := one_box W.joint.grows (hj j le_rfl)
  obtain ⟨S,Λ₁,h₀,h₁,h₂⟩ := (double_bound_on W.joint.grows (slab_measurable W hπ.continuous hb)
    (tailKernel ν b π) (tail_kernel_nonneg W.joint.free hπ.nonneg hb) hψ (tail_test W hπ hf hb hr hδ) hL).2 j
  refine ⟨fun i => Ω i ∪ Λ₁ i,fun Λ hΛ => ?_⟩
  have h₃ := h₂ Λ (hΛ.mono fun i hi => Finset.subset_union_right.trans hi)
  have h₄ : S ≤ (double ψ ψ (slab ν U v t b π)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (tail_finite W hπ hψ hf hb hr hδ)).mp h₁
  filter_upwards [hΩ,hΛ,h₃.eventually (gt_mem_nhds (show S < S+ε/2 by linarith only [hε]))] with i g₁ g₂ g₃
  have g₄ := g₁ (Λ i) (Finset.subset_union_left.trans g₂)
  rw [tail_kernel_eq,kernel_split (j := j) hψ hL]
  simp only [tail_kernel_eq] at g₄
  linarith only [g₃,g₄,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
