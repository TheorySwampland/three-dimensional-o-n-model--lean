module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Detection

/-! Approach the outer rim from below and the inner rim from above.
The strict gap between the two radii keeps the legs apart along the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Double (wedge both determinant)

theorem boundary_place (hs : 0 < s) (hs' : s < 1/4) {p : Location}
    (h₁ : radius p.1 = 1/2) (h₂ : radius p.2 = 2*s) : Place s (two p) := by
  have he : p.1 ≠ p.2 := fun h => by rw [h,h₂] at h₁; linarith
  have hr (i : Fin 2) : radius (two p i) ∈ Set.Icc (2*s) (1/2) := by
    fin_cases i
    · change radius p.1 ∈ _
      rw [h₁]
      exact ⟨by linarith,le_rfl⟩
    change radius p.2 ∈ _
    rw [h₂]
    exact ⟨le_rfl,by linarith⟩
  refine ⟨⟨Matrix.injective_pair_iff_ne.mpr he,?_,fun i => (hr i).2.trans_lt (by norm_num)⟩,
    hs,hs'.le,fun i => (hr i).1,fun i => (hr i).2⟩
  intro i hi
  have hi' := (mul_pos zero_lt_two hs).trans_le (hr i).1
  rw [hi] at hi'
  simp [radius] at hi'

theorem Profile.detect_boundary (r : Profile K Δ) (hu : Δ ≤ 3/4) (hs : 0 < s) (hs' : s < 1/4)
    {x y : Magnetic K Δ} (hx : ⟪x,vacuum K Δ⟫_ℝ = 0)
    (hy : ⟪x,flow (magneticExtension K) Δ s y⟫_ℝ = 0) (hp : r.Positive hu s x y)
    {p : Location} (h₁ : radius p.1 = 1/2) (h₂ : radius p.2 = 2*s) :
    determinant (vacuum K Δ) x y (r.point s p) = 0 := by
  let q (t : ℝ) : Location := ((1-t) • p.1,(1+t) • p.2)
  have hq : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous q := by unfold q; fun_prop
    simpa [q] using (show Tendsto q (𝓝[>] 0) (𝓝 (q 0)) from hc.continuousWithinAt)
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), Place s (two (q t)) ∧
      determinant (vacuum K Δ) x y (r.point s (q t)) = 0 := by
    have hg : 0 < 1/2 - 2*s := by linarith
    filter_upwards [Ioo_mem_nhdsGT hg] with t ht
    have ha : radius (q t).1 = (1-t)*(1/2) := by
      dsimp only [q]
      rw [radius_smul (by linarith only [ht.2,hs] : 0 ≤ 1-t),h₁]
    have hb : radius (q t).2 = (1+t)*(2*s) := by
      dsimp only [q]
      rw [radius_smul (by linarith only [ht.1] : 0 ≤ 1+t),h₂]
    have hl : 2*s < radius (q t).2 := by
      rw [hb]
      exact lt_mul_of_one_lt_left (by positivity) (lt_add_of_pos_right _ ht.1)
    have hu' : radius (q t).1 < 1/2 := by rw [ha]; linarith only [ht.1]
    have he : radius (q t).2 < radius (q t).1 := by
      rw [ha,hb]
      linarith only [ht.2,mul_lt_mul_of_pos_left (show 1/2+2*s < 1 by linarith) ht.1]
    have hn : (q t).1 ≠ (q t).2 := fun h => he.ne (congrArg radius h.symm)
    obtain ⟨W,hW⟩ := surround hs hs'.le hn (hl.trans he) hu' hl (he.trans hu')
    exact ⟨W.pair (interior_subset hW),r.detect hu ⟨hs,by linarith⟩ hx hy hp W hW⟩
  have hz := boundary_place hs hs' h₁ h₂
  have hm (v : Magnetic K Δ) :
      Tendsto (fun t => r.point s (q t) v) (𝓝[>] 0) (𝓝 (r.point s p v)) :=
    (r.moving ![true,false] (by decide) (hi.mono fun _ h => h.1) hz
      ((continuous_two.tendsto p).comp hq)).2 v
  have hd : Tendsto (fun t => determinant (vacuum K Δ) x y (r.point s (q t))) (𝓝[>] 0)
      (𝓝 (determinant (vacuum K Δ) x y (r.point s p))) :=
    (((tendsto_const_nhds.inner (𝕜 := ℝ) (hm y)).mul
      (tendsto_const_nhds.inner (𝕜 := ℝ) (hm (vacuum K Δ)))).sub
      ((tendsto_const_nhds.inner (𝕜 := ℝ) (hm (vacuum K Δ))).mul
        (tendsto_const_nhds.inner (𝕜 := ℝ) (hm y))))
  exact tendsto_nhds_unique hd (tendsto_const_nhds.congr' (hi.mono fun _ h => h.2.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
