module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Difference

/-! A bounded reflection norm for magnetic difference quotients.
The double difference uses the reflected velocity in the first block
and the original velocity in the second. Its first derivative vanishes
by linearity of the derivative of the compact moment kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction

variable {ρ : ℝ} {K : Kernel 2} {m : ℕ}

private theorem rectangle {n : ℕ} {G : Config 2 n → ℝ} {x : Config 2 n}
    (hg : AnalyticAt ℝ G x) (u v : Config 2 n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      G (x + t • (u+v)) - G (x+t • u) - G (x+t • v) + G x ≤ C * t^2 := by
  let L := fderiv ℝ G x
  let Y (w : Config 2 n) := fun t : ℝ => x + t • w
  have hy (w : Config 2 n) : Y w 0 = x := by simp only [Y, zero_smul, add_zero]
  have hd (w : Config 2 n) : HasDerivAt (G ∘ Y w) (L w) 0 := by
    have h : HasFDerivAt G L (Y w 0) := by rw [hy]; exact hg.differentiableAt.hasFDerivAt
    have h' : HasDerivAt (Y w) w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
    exact h.comp_hasDerivAt 0 h'
  have hc (w : Config 2 n) : ContDiffAt ℝ ∞ (G ∘ Y w) 0 := by
    have h : ContDiffAt ℝ ∞ G (Y w 0) := by rw [hy]; exact hg.contDiffAt
    exact h.comp 0 (show ContDiffAt ℝ ∞ (Y w) 0 by unfold Y; fun_prop)
  have he := ((hd (u+v)).sub (hd u)).sub (hd v)
  rw [map_add, add_sub_cancel_left, sub_self] at he
  obtain ⟨C, hC⟩ := Shear.vanishing_slope (((hc (u+v)).sub (hc u)).sub (hc v)) he
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hC] with t ht
  simp only [Function.comp_apply, hy, sub_self, zero_sub, sub_neg_eq_add,
    Real.norm_eq_abs] at ht
  exact (le_abs_self _).trans (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))

private theorem plane_perturb {y : Config 2 m} (hy : Function.Injective y)
    (ha : ∀ i, ρ/2 < y i 0) (v : Config 2 m) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Function.Injective (y + t • v) ∧ ∀ i, ρ/2 < (y + t • v) i 0 := by
  have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
    simpa only [zero_smul, add_zero] using
      ((show Continuous (fun t : ℝ => y + t • v) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
  refine ht.eventually ((isOpen_injective_config m).mem_nhds hy) |>.and ?_
  exact eventually_all.mpr fun i =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) 0).eventually_const_lt (ha i)

private theorem plane_norm_pair (K : Kernel 2) (a b : PlaneWord ρ) (t : ℝ) :
    planeNorm K ρ ![a,b] ![t⁻¹, -t⁻¹] =
      Real.sqrt ((planePair K ρ a a - planePair K ρ a b -
        planePair K ρ b a + planePair K ρ b b) / t^2) := by
  simp only [planeNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  rw [div_eq_mul_inv, ← inv_pow]
  ring

theorem plane_difference (hk : ∀ n l x, Function.Injective x → AnalyticAt ℝ (K n l) x)
    (_hρ : 0 < ρ) (l : Fin m → Fin 2) {y : Config 2 m}
    (hy : Function.Injective y) (ha : ∀ i, ρ/2 < y i 0) (v : Config 2 m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ hy' ha', planeNorm K ρ ![⟨m,l,y+t • v,hy',ha'⟩,⟨m,l,y,hy,ha⟩] ![t⁻¹,-t⁻¹] ≤ C := by
  let a : PlaneWord ρ := ⟨m,l,y,hy,ha⟩
  let L := Fin.append l l
  let X := Fin.append (planeMirror ρ ∘ y) y
  let U := Fin.append ((QFTInfra.CFT.reflection axisTime).mulVec ∘ v) (0 : Config 2 m)
  let V := Fin.append (0 : Config 2 m) v
  have hg : AnalyticAt ℝ (K (m+m) L) X := hk _ _ _ (plane_distinct a a)
  have hmove (s t : ℝ) :
      Fin.append (planeMirror ρ ∘ (y + s • v)) (y + t • v) = X + s • U + t • V := by
    funext i
    cases i using Fin.addCases <;>
      simp only [X, U, V, Fin.append_left, Fin.append_right, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, Function.comp_apply, planeMirror, Matrix.mulVec_add,
        Matrix.mulVec_smul, smul_zero, add_zero]
    abel
  obtain ⟨C,hC,hb⟩ := rectangle hg U V
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, plane_perturb hy ha v, hb] with t ht hty hbt
  refine ⟨hty.1, hty.2, ?_⟩
  rw [plane_norm_pair]
  refine Real.sqrt_le_sqrt ((div_le_iff₀ (sq_pos_of_pos (show 0 < t from ht))).mpr ?_)
  have h₁ := hmove t 0
  have h₂ := hmove 0 t
  simp only [zero_smul, add_zero] at h₁ h₂
  rw [smul_add, ← add_assoc] at hbt
  change K _ L (Fin.append (planeMirror ρ ∘ (y+t • v)) (y+t • v)) -
    K _ L (Fin.append (planeMirror ρ ∘ (y+t • v)) y) -
    K _ L (Fin.append (planeMirror ρ ∘ y) (y+t • v)) + K _ L X ≤ _
  rw [hmove, h₁, h₂]
  exact hbt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
