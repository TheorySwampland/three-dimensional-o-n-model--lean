module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.SoftPair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed first window has a bounded information price against
arbitrarily large partners separated by a common positive distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open Lower.Contact (size test)
open scoped Topology

theorem price {b : ℕ → Length.Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
    (hb : Sheet.Block) (hm : Sheet.Moment) (ha : Amplitude)
    (ht : Tendsto t U atTop)
    (hz : Tendsto (fun i => exp (t i) * Thermal.m (b i)) U (𝓝 0)) :
    Price b t U where
  soft := fun _ hω {_ _} hA hB hd => Contact.soft_pair hm hz ht hω hA hB hd
  bounded := by
    intro ω _ A F hA hsep
    have hAF : closure A ⊆ (closure F)ᶜ := fun _ hx hy => Set.disjoint_left.mp hsep hx hy
    obtain ⟨d,hd,hF⟩ := hA.bounded.isCompact_closure.exists_cthickening_subset_open
      isClosed_closure.isOpen_compl hAF
    obtain ⟨D,c,_,_,hc⟩ := Region.estimate hb ha hd
    obtain ⟨K,hK⟩ := size t ω hA
    let k := max K 1
    refine ⟨c*k^2+1,fun B hB hBF => Light.eventually_mesh.mpr ?_⟩
    filter_upwards [(tendsto_exp_atTop.comp ht).eventually_ge_atTop D] with i hi
    let N := exp (t i)
    let X := test t ω A
    let Y := test t ω B
    have hN : 0 < N := exp_pos _
    have hR : N ≤ k*N := le_mul_of_one_le_left hN.le (le_max_right _ _)
    have hgap : ∀ x ∈ X i 0, ∀ y ∈ Y i 0,
        Equator.Rim.gap d N / 1000 ≤ ‖position (ω i) x - position (ω i) y‖ := by
      intro x hx y hy
      obtain ⟨z,hz,hzx⟩ := (mem_sites (hA.magnify hN).bounded).mp hx
      obtain ⟨w,hw,hwy⟩ := (mem_sites (hB.magnify hN).bounded).mp hy
      have hwz : d < ‖w-z‖ := by
        by_contra! h
        exact hF (mem_cthickening_of_dist_le w z d (closure A) (subset_closure hz)
          (by rwa [dist_eq_norm])) (subset_closure (hBF hw))
      rw [← hzx,← hwy]
      change _ ≤ ‖N • z - N • w‖
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg hN.le,norm_sub_rev z w]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hwz.le hN.le)
      unfold Equator.Rim.gap Equator.Rim.ρ
      linarith only [mul_pos hd hN]
    have hxy : Disjoint (X i 0) (Y i 0) := sites_disjoint (hA.magnify hN) (hB.magnify hN)
      (Set.disjoint_image_of_injective (smul_right_injective ℂ hN.ne')
        (hsep.mono subset_closure (hBF.trans subset_closure))) _
    filter_upwards [hc (b i) N (k*N) hN hi hR 0 (ω i) (X i 0),
      Equator.Plane.Limit.eventually_layer (X i 0),Equator.Plane.Limit.eventually_layer (Y i 0)]
      with n hn hx hy
    apply (Patch.limit (A := X) (C := Y) b i n hxy hx hy).eventually_le_const
    refine lt_of_le_of_lt ?_ (lt_add_one _)
    have hp : ∀ x ∈ X i 0, ‖position (ω i) x - 0‖ ≤ 100*(k*N) := by
      intro x hx
      rw [sub_zero]
      exact (hK i x hx).trans (by
        change N*K ≤ 100*(k*N)
        linarith only [mul_le_mul_of_nonneg_right (show K ≤ k from le_max_left _ _) hN.le,hR,hN])
    have hu := hn (X i 0) (Y i 0) ∅ (Finset.Subset.refl _) hy (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) hp hgap
    rwa [mul_div_cancel_right₀ _ hN.ne'] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
