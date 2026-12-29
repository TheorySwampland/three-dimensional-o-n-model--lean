module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! Uniform information bounds with a fixed physical gap and no diameter bound on the far side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : Net H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index}

open PulseWord.Algebra Metric
open MeasureTheory
variable {A B F : Set ℂ}

theorem lattice_gap (hA : Sweep.Window A) (hf : IsClosed F)
    (hd : Disjoint (closure A) F) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ A, ∀ b ∈ F, d ≤ ‖a-b‖ := by
  obtain ⟨d,hp,he⟩ := hA.bounded.isCompact_closure.exists_thickening_subset_open
    hf.isOpen_compl (fun _ hx hy => Set.disjoint_left.mp hd hx hy)
  refine ⟨d,hp,fun a ha b hb => le_of_not_gt fun h => he ?_ hb⟩
  exact mem_thickening_iff.mpr ⟨a,subset_closure ha,by rwa [dist_comm,dist_eq_norm]⟩

/-- The cost is uniform in the remote partner, which only needs to
stay in a fixed closed set disjoint from the probe closure. -/
theorem sample_uniform (ht : Tendsto t U atTop) (ω : ℕ → Circle × ℂ)
    (hA : Sweep.Window A) (hf : IsClosed F) (hd : Disjoint (closure A) F) :
    ∃ C : ℝ, ∀ B : Set ℂ, Sweep.Window B → B ⊆ F →
      ∀ᶠ p in Light.mesh U, Light.Patch.cost (test t ω A) (test t ω B) p ≤ C := by
  obtain ⟨d,hp,he⟩ := lattice_gap hA hf hd
  obtain ⟨K,hk⟩ := Contact.size t ω hA
  obtain ⟨D,c,_,_,hu⟩ := Rim.Region.estimate (show (0:ℝ) < 1 by norm_num)
  let r := max d K
  refine ⟨c*(r/d)^2+1,fun B hB hBF => Light.eventually_mesh.mpr ?_⟩
  have hN := tendsto_exp_atTop.comp ht
  filter_upwards [hN.eventually_ge_atTop (D/d)] with i hi
  let N := exp (t i)
  have hn : 0 < N := exp_pos _
  have hs : 0 < N*d := mul_pos hn hp
  have hr : N*d ≤ N*r := mul_le_mul_of_nonneg_left (le_max_left ..) hn.le
  let a := test t ω A i 0
  let b := test t ω B i 0
  have hd₀ : Disjoint a b := sites_disjoint (hA.magnify hn) (hB.magnify hn)
    ((disjoint_image_iff (MulAction.injective₀ hn.ne')).mpr (hd.mono subset_closure hBF)) (ω i)
  filter_upwards [Plane.Limit.eventually_layer a, Plane.Limit.eventually_layer b,
    hu _ _ hs ((div_le_iff₀ hp).mp hi) hr 0 (ω i) a] with n ha hb h

  have hh : ∀ x ∈ a, ∀ y ∈ b, Rim.gap 1 (N*d)/1000 ≤ ‖position (ω i) x-position (ω i) y‖ := by
    intro x hx y hy
    obtain ⟨z,hz,hx'⟩ := (mem_sites (hA.magnify hn).bounded).mp hx
    obtain ⟨w,hw,hy'⟩ := (mem_sites (hB.magnify hn).bounded).mp hy
    rw [← hx',← hy',← smul_sub,norm_smul,Real.norm_of_nonneg hn.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he z hz w (hBF hw)) hn.le)
    unfold Rim.gap Rim.ρ
    linarith only [hs]
  have hm := h a b ∅ (Finset.Subset.refl _) hb (Finset.empty_subset _)
    (by simp) (by simp) (by
      intro x hx
      rw [sub_zero]
      exact (hk i x hx).trans ((mul_le_mul_of_nonneg_left (show K ≤ r from le_max_right ..)
        hn.le).trans (by linarith only [hr,hs]))) hh
  rw [mul_div_mul_left _ _ hn.ne'] at hm
  exact ((Light.Patch.limit (A := test t ω A) (C := test t ω B) i n hd₀ ha hb).eventually_lt_const
    (hm.trans_lt (lt_add_one _))).mono fun _ hk => hk.le

theorem Pairs.bound [V.NeBot] (h : Pairs Ω M t V) (hV : V ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (hΩ : ‖Ω‖ = 1)
    (ha : IsOpen A) (ha' : Sweep.Window A) (hf : IsClosed F) (hd : Disjoint (closure A) F) :
    ∃ C : ℝ, ∀ B : Set ℂ, IsOpen B → Sweep.Window B → B ⊆ F →
      FiniteInfo Ω (M A) (M B) ∧ mutualInfo Ω (M A) (M B) ≤ C := by
  obtain ⟨ω,hω⟩ := ae_mem_cell.exists
  let w : ℕ → Circle × ℂ := fun _ => ω
  obtain ⟨C,hC⟩ := sample_uniform ht w ha' hf hd
  refine ⟨C,fun B hb hb' hB => ?_⟩
  have hs := h w (fun _ => hω) ha ha' hb hb' (hd.mono_right (closure_minimal hB hf))
  have hu := (hC _ hb' hB).filter_mono hV
  have hp := Light.Patch.positive (test t w A) (test t w B)
  have hn := Light.Patch.normalized (test t w A) (test t w B)
  have hi := hs.finite hp hn hΩ hu
  refine ⟨hi,le_of_not_gt fun hx => ?_⟩
  obtain ⟨_,hlt,hle⟩ := ((hs.lower hp hn hi hx).and hu).exists
  exact hlt.not_ge hle

theorem Pairs.finite [V.NeBot] (h : Pairs Ω M t V) (hV : V ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (hΩ : ‖Ω‖ = 1) (ha : IsOpen A) (ha' : Sweep.Window A)
    (hb : IsOpen B) (hb' : Sweep.Window B) (hd : Disjoint (closure A) (closure B)) :
    FiniteInfo Ω (M A) (M B) := by
  obtain ⟨_,he⟩ := h.bound hV ht hΩ ha ha' isClosed_closure hd
  exact (he B hb hb' subset_closure).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
