module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.LocalDisc

/-! A positive log-concave factor on the projected disc restricts to a
positive log-concave factor on each chord. Multiplication preserves the
positive interval of an existing profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Multi

theorem multiply_profile (w : Profile) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun u => Real.log (f u))) :
    LineWeight (w.val * f) := by
  have he : positivePart (w.val * f) = positivePart w.val := by
    ext u
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp [positivePart,mul_pos_iff_of_pos_right (hp u hu)]
    · simp [positivePart,hu,-mem_Icc]
  obtain ⟨C,hC⟩ := w.property.bounded
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    hf.continuousOn
  refine ⟨fun u hu => mul_nonneg (w.property.nonneg u hu) (hp u hu).le,
    w.property.measurable.mul hf.measurable,⟨C*f x,?_⟩,by rw [he]; exact w.property.interior_pos,?_⟩
  · intro u hu
    exact mul_le_mul (hC u hu) (hmax hu) (hp u hu).le
      ((w.property.nonneg u hu).trans (hC u hu))
  · rw [he]
    have hg := hl.subset (show positivePart w.val ⊆ Icc 0 1 from fun _ h => h.1)
      w.property.concave.1
    apply (w.property.concave.add hg).congr
    intro u hu
    exact (Real.log_mul hu.2.ne' (hp u hu.1).ne').symm

variable {N : ℕ+} {i j : Fin N} {T : Type} {g : T → Transverse i j → ℝ}

theorem param_affine (c : Chord (Transverse i j)) (u v a b : ℝ) (hs : a+b=1) :
    c.param (a*u + b*v) = a • c.param u + b • c.param v := by
  simp only [Chord.param,Chord.along,smul_add,smul_smul,c.height_affine u v a b hs]
  rw [add_add_add_comm,← add_smul,hs,one_smul,← add_smul]

theorem weighted_profile (hg : IsChargeWeight i j g) (t : T)
    (c : Chord (Transverse i j)) (w : Profile) :
    ∃ w' : Profile, ∀ u : unitInterval, w'.val u.val = w.val u.val * g t (c.point u).val := by
  have hc : Continuous (fun u : unitInterval => g t (c.point u).val) :=
    (hg.continuousOn t).comp_continuous (continuous_subtypeVal.comp c.continuous_point)
      (fun u => (c.point u).property)
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq isClosed_Icc
    (show C(unitInterval,ℝ) from ⟨_,hc⟩)
  have he (u) (hu : u ∈ Icc (0:ℝ) 1) : f u = g t (c.param u) :=
    ContinuousMap.congr_fun hf ⟨u,hu⟩
  have hp (u) (hu : u ∈ Icc (0:ℝ) 1) : 0 < f u :=
    (he u hu).symm ▸ hg.positive t _ (c.param_mem hu)
  have hl : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun u => Real.log (f u)) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro u hu v hv a b ha hb hs
    have hm := convex_Icc (0:ℝ) 1 hu hv ha hb hs
    simp only [he u hu,he v hv,he _ hm]
    rw [smul_eq_mul a u,smul_eq_mul b v,param_affine _ _ _ _ _ hs]
    exact (hg.concave t).2 (c.param_mem hu) (c.param_mem hv) ha hb hs
  refine ⟨⟨w.val * f,multiply_profile w f.continuous hp hl⟩,?_⟩
  intro u
  exact congrArg (fun b => w.val u.val * b) (he u.val u.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
