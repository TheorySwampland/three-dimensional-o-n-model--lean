module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Fold

/-! A nonnegative integer-plane insertion with kernel K. The input
and output sides receive half the horizontal weight apiece. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

variable {I T : Type} [Fintype I]
  {M : ℝ} {K : Kernel I} {W : Config T → ℝ}

def amplitude (m : Critical.Mirror T) (W : Config T → ℝ) (σ : Config T) : ℝ :=
  Real.sqrt (W (fold m σ))

def cut (m : Critical.Mirror T) (j : I ↪ T) (W : Config T → ℝ)
    (K : Kernel I) (σ : Config T) : ℝ :=
  K.act (fun y => amplitude m W (overwrite j σ y)) (σ ∘ j) / amplitude m W σ

variable (m : Critical.Mirror T) (j : I ↪ T)

theorem cut_nonneg (W : Config T → ℝ) (K : Kernel I) (σ : Config T) :
    0 ≤ cut m j W K σ :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (K.positive _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

theorem amplitude_positive (hw : ∀ σ, 0 < W σ) (σ : Config T) :
    0 < amplitude m W σ := Real.sqrt_pos.mpr (hw _)

variable [Fintype T]

theorem continuous_cut (hc : Continuous W) (hw : ∀ σ, 0 < W σ) (K : Kernel I) :
    Continuous (cut m j W K) := by
  have ha : Continuous (amplitude m W) := (hc.comp (continuous_fold m)).sqrt
  refine Continuous.div ?_ ha (fun σ => (amplitude_positive m hw σ).ne')
  refine continuous_integral (f := fun σ y =>
    K.value (σ ∘ j, y) * amplitude m W (overwrite j σ y)) ?_
  exact (K.continuous.comp ((continuous_pi fun i =>
    (continuous_apply (j i)).comp continuous_fst).prodMk continuous_snd)).mul
    (ha.comp (continuous_write j))

omit [Fintype T] in
private theorem whole (hw : ∀ σ, 0 < W σ)
    (hs : ∀ σ : Config T, ∃ G : Config ↥m.side → ℝ, ∀ η ζ,
      W (m.stitch σ η ζ) = G η * G ζ)
    (σ : Config T) (η ζ : Config ↥m.side) :
    W (m.stitch σ η ζ) =
      amplitude m W (m.stitch σ η ζ) * amplitude m W (m.stitch σ ζ η) := by
  obtain ⟨G,hG⟩ := hs σ
  have h : W (m.stitch σ η η) * W (m.stitch σ ζ ζ) =
      W (m.stitch σ η ζ) ^ 2 := by
    simp_rw [hG]
    ring
  rw [amplitude,amplitude,fold_stitch,fold_stitch,
    ← Real.sqrt_mul (hw _).le,h,Real.sqrt_sq (hw _).le]

theorem estimate (hj : ∀ i, m.flip (j i) = j i)
    (hc : Continuous W) (hw : ∀ σ, 0 < W σ)
    (hs : ∀ σ : Config T, ∃ G : Config ↥m.side → ℝ, ∀ η ζ,
      W (m.stitch σ η ζ) = G η * G ζ)
    (hb : K.Bound M) :
    (∫ σ, cut m j W K σ * W σ ∂prior T) ≤ M * ∫ σ, W σ ∂prior T := by
  let F (σ : Config T) := M * W σ - cut m j W K σ * W σ
  have hz : 0 ≤ ∫ σ, F σ ∂prior T := by
    have hf : Continuous F :=
      (continuous_const.mul hc).sub ((continuous_cut m j hc hw K).mul hc)
    refine integral_stitch m j hf fun σ => ?_
    let g (x : Config I) (η : Config ↥m.side) :=
      Real.sqrt (W (overwrite j (m.stitch σ η η) x))
    have hg : Continuous (uncurry g) := by
      have hm : Continuous (fun p : Config I × Config ↥m.side => m.stitch σ p.2 p.2) :=
        (continuous_stitch m σ).comp (continuous_snd.prodMk continuous_snd)
      exact (hc.comp ((continuous_write j).comp (hm.prodMk continuous_fst))).sqrt
    have hg' (x : Config I) (η ζ : Config ↥m.side) :
        amplitude m W (overwrite j (m.stitch σ η ζ) x) = g x η := by
      rw [write_stitch m hj,amplitude,fold_stitch]
      dsimp only [g]
      rw [write_stitch m hj]
    have hp (x : Config I) (η : Config ↥m.side) : 0 < g x η := Real.sqrt_pos.mpr (hw _)
    have he (η ζ : Config ↥m.side) (x : Config I) :
        F (overwrite j (m.stitch σ η ζ) x) =
          (M * g x η - K.act (fun y => g y η) x) * g x ζ := by
      have hy : overwrite j (m.stitch σ η ζ) x ∘ j = x :=
        funext (fun i => overwrite_at j _ _ i)
      have hW : W (overwrite j (m.stitch σ η ζ) x) = g x η * g x ζ := by
        rw [write_stitch m hj, whole m hw hs]
        rw [← write_stitch m hj, ← write_stitch m hj,hg',hg']
      dsimp only [F,cut]
      rw [hW,hy,hg']
      simp_rw [write_write,hg']
      rw [sub_mul,mul_assoc,← mul_assoc (K.act _ _ / _),div_mul_cancel₀ _ (hp x η).ne']
    simp_rw [he]
    exact hb.average hg
  have hi : Continuous (fun σ => M * W σ) := continuous_const.mul hc
  have hi' : Continuous (fun σ => cut m j W K σ * W σ) :=
    (continuous_cut m j hc hw K).fun_mul hc
  unfold F at hz
  rw [integral_sub (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi'.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul] at hz
  exact sub_nonneg.mp hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
