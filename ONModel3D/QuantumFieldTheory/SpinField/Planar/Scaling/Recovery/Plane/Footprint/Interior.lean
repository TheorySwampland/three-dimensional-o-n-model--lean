module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
import Mathlib.Tactic.Linarith

/-! A compact interior margin permits open enlargement and the placement
of each sufficiently small patch in a closed coordinate square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint

open Set Metric Critical

variable {K V E : Set ℂ}

theorem exists_open_inside (hK : IsCompact K) (hE : IsOpen E) (hKE : K ⊆ E) :
    ∃ V : Set ℂ, IsOpen V ∧ IsCompact (closure V) ∧ K ⊆ V ∧ closure V ⊆ E := by
  obtain ⟨d,hd,hsub⟩ := hK.exists_cthickening_subset_open hE hKE
  have hc := closure_thickening_subset_cthickening d K
  refine ⟨thickening d K,isOpen_thickening,?_,self_subset_thickening hd _,hc.trans hsub⟩
  exact isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hK.isBounded.cthickening.subset hc⟩

theorem J0_le_J_of_compact (μ : FieldLaw 2) (hK : IsCompact K) (hE : IsOpen E) (hKE : K ⊆ E) :
    J0 μ K ≤ J μ E := by
  obtain ⟨V,ho,hc,hKV,hVE⟩ := exists_open_inside hK hE hKE
  exact (J0_mono hKV).trans (J0_le_J ho hc hVE)

/-- A closed axis-aligned square in the observation plane. -/
def square (z : ℂ) (δ : ℝ) : Set ℂ := {w | |w.re-z.re| ≤ δ ∧ |w.im-z.im| ≤ δ}

private theorem square_subset_ball (z : ℂ) (δ : ℝ) : square z δ ⊆ closedBall z (2*δ) := by
  intro w hw
  rw [mem_closedBall,dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im (w-z)).trans (by
    rw [Complex.sub_re,Complex.sub_im,two_mul]
    exact add_le_add hw.1 hw.2)

theorem square_compact (z : ℂ) (δ : ℝ) : IsCompact (square z δ) := by
  refine (isCompact_closedBall (x := z) (r := 2*δ)).of_isClosed_subset ?_ (square_subset_ball z δ)
  have hre : IsClosed {w : ℂ | |w.re-z.re| ≤ δ} :=
    isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const
  have him : IsClosed {w : ℂ | |w.im-z.im| ≤ δ} :=
    isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const
  exact hre.inter him

theorem exists_small_square (hc : IsCompact (closure V)) (ho : IsOpen E) (hVE : closure V ⊆ E) :
    ∃ δ > 0, ∀ K : Set ℂ, IsCompact K → K ⊆ V → K.Nonempty → Metric.diam K < δ →
      ∃ z ∈ V, K ⊆ square z δ ∧ square z δ ⊆ E := by
  obtain ⟨d,hd,hsub⟩ := hc.exists_thickening_subset_open ho hVE
  let δ := d/3
  have hδ : 0 < δ := div_pos hd (by norm_num)
  refine ⟨δ,hδ,fun K hK hKV ⟨z,hz⟩ hwidth => ⟨z,hKV hz,?_,?_⟩⟩
  · intro w hw
    have h := (dist_le_diam_of_mem hK.isBounded hw hz).trans hwidth.le
    rw [dist_eq_norm] at h
    exact ⟨by simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w-z)).trans h,
      by simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w-z)).trans h⟩
  · intro w hw
    have hf := mem_closedBall.mp (square_subset_ball z δ hw)
    exact hsub (mem_thickening_iff.mpr ⟨z,subset_closure (hKV hz),hf.trans_lt (by dsimp [δ]; linarith only [hd])⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint
end
