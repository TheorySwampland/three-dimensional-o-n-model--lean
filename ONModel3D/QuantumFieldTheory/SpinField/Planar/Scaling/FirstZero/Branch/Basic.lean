module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Definition

/-! Restrict a family to holomorphic curves on open subsets of the
complex plane. Local uniform convergence survives restriction to each
curve, so the one-variable limit theorem applies there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter

theorem Entire.of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot] {F : ι → Family} {H : Family}
    (h : ∀ i, Entire (F i)) (ht : TendstoLocallyUniformly F H L) : Entire H where
  continuous := ht.continuous (Eventually.of_forall fun i => (h i).continuous).frequently
  curve hU _ _ hu hv := by
    have hc := (tendstoLocallyUniformlyOn_univ.mpr ht).comp _
      (Set.mapsTo_univ _ _) (hu.continuousOn.prodMk hv.continuousOn)
    exact hc.differentiableOn (Eventually.of_forall fun i => (h i).curve hU hu hv) hU

variable {F G : Family}

theorem Entire.left (h : Entire F) (s : ℂ) : Differentiable ℂ (fun w => F (w,s)) :=
  differentiableOn_univ.mp (h.curve isOpen_univ differentiableOn_id (differentiableOn_const s))

theorem Entire.right (h : Entire F) (w : ℂ) : Differentiable ℂ (fun s => F (w,s)) :=
  differentiableOn_univ.mp (h.curve isOpen_univ (differentiableOn_const w) differentiableOn_id)

theorem entire_const (c : ℂ) : Entire (fun _ => c) where
  continuous := continuous_const
  curve _ _ _ _ _ := differentiableOn_const c

theorem entire_fst : Entire Prod.fst where
  continuous := continuous_fst
  curve _ _ _ hu _ := hu

theorem entire_snd : Entire Prod.snd where
  continuous := continuous_snd
  curve _ _ _ _ hv := hv

theorem Entire.add (h : Entire F) (g : Entire G) : Entire (F + G) where
  continuous := h.continuous.add g.continuous
  curve hU _ _ hu hv := (h.curve hU hu hv).add (g.curve hU hu hv)

theorem Entire.sub (h : Entire F) (g : Entire G) : Entire (F - G) where
  continuous := h.continuous.sub g.continuous
  curve hU _ _ hu hv := (h.curve hU hu hv).sub (g.curve hU hu hv)

theorem Entire.mul (h : Entire F) (g : Entire G) : Entire (F * G) where
  continuous := h.continuous.mul g.continuous
  curve hU _ _ hu hv := (h.curve hU hu hv).mul (g.curve hU hu hv)

theorem Entire.div_const (h : Entire F) (c : ℂ) : Entire (fun p => F p / c) where
  continuous := h.continuous.div_const c
  curve hU _ _ hu hv := (h.curve hU hu hv).div_const c

theorem Entire.pow (h : Entire F) (n : ℕ) : Entire (F ^ n) where
  continuous := h.continuous.pow n
  curve hU _ _ hu hv := (h.curve hU hu hv).pow n

theorem entire_affine {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Entire (affine f g) where
  continuous := (hf.continuous.comp continuous_fst).add
    (continuous_snd.mul (hg.continuous.comp continuous_fst))
  curve _ _ _ hu hv := (hf.comp_differentiableOn hu).add
    (hv.mul (hg.comp_differentiableOn hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
