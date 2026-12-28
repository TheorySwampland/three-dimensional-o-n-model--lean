module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Invariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Column

/-! Independence of the central dilation and rotation from the chosen shell.
Exterior magnetic points can be arbitrarily close to each other, because only
the center must be isolated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux

open QFTInfra.CFT Insertion.Radial
open Fixed.Construction.Response (continuous_weight integrable_weight)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n k : ℕ} {x : Config 2 n} {u : Point 2}

theorem inside_band (hk : 4 ≤ k) (hu : u ∈ tsupport (band 4 k 0)) :
    u ≠ 0 ∧ radius u < 1 := by
  obtain ⟨hb, hn⟩ := band_support hk 0 hu
  have hv : ‖u‖ ≤ 1/8 := by
    simpa only [Metric.mem_closedBall, dist_zero_right,
      show 2 * width 4 = 1/8 by norm_num [width]] using hb
  have hd (i : Fin 3) : u i ^ 2 ≤ (1/8:ℝ)^2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm u i).trans hv) _
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i
  refine ⟨hn, ?_⟩
  rw [radius, Real.sqrt_lt' one_pos]
  exact h.trans_lt (by norm_num)

theorem interior_traction (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (b : Fin 3) :
    Continuous (traction G (Fin.cons i l) 4 (Fin.cons 0 (inversion ∘ x)) 0 b) := by
  refine continuous_finsetSum _ fun a _ => continuous_weight (normal_smooth a).continuous ?_
  intro z hz
  obtain ⟨hne, hr⟩ := transition_inside (normal_support a hz)
  exact (entry_smooth hg _ (double_distinct hne hr hx) a b).continuousAt

theorem interior_traction_integrable (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (a b : Fin 3) :
    Integrable (fun z =>
      traction G (Fin.cons i l) 4 (Fin.cons 0 (inversion ∘ x)) 0 b z * z a) :=
  ((interior_traction hg hx i l b).mul (continuous_apply a)).integrable_of_hasCompactSupport
    (traction_compact _ _ _ _ _ _).mul_right

theorem interior_entry_integrable (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (hk : 4 ≤ k) (a b : Fin 3) :
    Integrable (fun z => entry G (Fin.cons i l) (Fin.cons 0 (inversion ∘ x)) a b z *
      band 4 k 0 z) := by
  refine integrable_weight (band_smooth _ _ _).continuous (band_compact hk _) ?_
  intro z hz
  obtain ⟨hne, hr⟩ := inside_band hk hz
  exact (entry_smooth hg _ (double_distinct hne hr hx) a b).continuousAt

theorem affine_origin (G : ScalarStressKernel 2 (Fin 2)) (l : Fin (n+1) → Fin 2)
    (y : Config 2 n) (a b : Fin 3) (k : ℕ) :
    affine G l 0 a b k (Fin.cons 0 y) =
      -(∫ z, traction G l k (Fin.cons 0 y) 0 b z * z a) := by
  simp only [affine, mode, Fin.cons_zero, sub_zero]

theorem interior_affine_sub (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (hk : 4 ≤ k)
    (hy : Apart k (Fin.cons 0 (inversion ∘ x))) (a b : Fin 3) :
    affine G (Fin.cons i l) 0 a b 4 (Fin.cons 0 (inversion ∘ x)) -
      affine G (Fin.cons i l) 0 a b k (Fin.cons 0 (inversion ∘ x)) =
      ∫ z, entry G (Fin.cons i l) (Fin.cons 0 (inversion ∘ x)) a b z * band 4 k 0 z := by
  let y : Config 2 (n+1) := Fin.cons (0 : Point 2) (inversion ∘ x)
  let L : Fin (n+1) → Fin 2 := Fin.cons i l
  let f := fun z : Point 2 => z a
  let φ := fun z => band 4 k 0 z * f z
  have hm := band_smooth 4 k 0
  have hf : ContDiff ℝ ∞ f := contDiff_apply ℝ _ a
  have hsep : ∀ z ∈ tsupport φ, Function.Injective (Fin.cons z y) := by
    intro z hz
    obtain ⟨hne, hr⟩ := inside_band hk (tsupport_mul_subset_left hz)
    exact double_distinct hne hr hx
  have ht := null_flux hg L b (hm.mul hf) (band_compact hk _).mul_right hsep
  have he (z : Point 2) :
      (∑ t, entry G L y t b z * fderiv ℝ φ z (Pi.single t 1)) =
        traction G L 4 y 0 b z * z a - traction G L k y 0 b z * z a +
          entry G L y a b z * band 4 k 0 z := by
    have hd : fderiv ℝ f z = ContinuousLinearMap.proj a := (hasFDerivAt_apply _ _).fderiv
    have hsingle : entry G L y a b z * band 4 k 0 z =
        ∑ t : Fin 3, entry G L y t b z * (band 4 k 0 z * ((Pi.single t 1 : Point 2) a)) := by
      simp [Pi.single_apply, mul_ite]
    rw [hsingle]
    simp only [φ, fderiv_fun_mul (hm.differentiable (by simp) z)
      (hf.differentiable (by simp) z), hd, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, traction, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [band, fderiv_sub ((gate_smooth _ _).differentiable (by simp) z)
      ((gate_smooth _ _).differentiable (by simp) z), sub_apply]
    simp only [y, Fin.cons_zero, f]
    ring
  have h₁ := interior_traction_integrable hg hx i l a b
  have h₂ := traction_integrable hg hy L 0 b (continuous_apply a)
  have h₃ := interior_entry_integrable hg hx i l hk a b
  change (∫ z, ∑ t, entry G L y t b z * fderiv ℝ φ z (Pi.single t 1)) = 0 at ht
  simp only [he] at ht
  rw [integral_add (h₁.sub' h₂) h₃, integral_sub h₁ h₂] at ht
  rw [affine_origin, affine_origin]
  unfold L at ht
  linarith only [ht]

theorem interior_dilation (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (hk : 4 ≤ k)
    (hy : Apart k (Fin.cons 0 (inversion ∘ x))) :
    dilation G (Fin.cons i l) 0 4 (Fin.cons 0 (inversion ∘ x)) =
      dilation G (Fin.cons i l) 0 k (Fin.cons 0 (inversion ∘ x)) := by
  apply sub_eq_zero.mp
  rw [dilation, dilation, ← Finset.sum_sub_distrib]
  simp only [interior_affine_sub hg hx i l hk hy]
  rw [← integral_finsetSum _ (fun a _ => interior_entry_integrable hg hx i l hk a a)]
  have he (z : Point 2) : ∑ a,
      entry G (Fin.cons i l) (Fin.cons 0 (inversion ∘ x)) a a z * band 4 k 0 z = 0 := by
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ tsupport (band 4 k 0)
    · obtain ⟨hne, hr⟩ := inside_band hk hz
      rw [entry_trace hg.stress _ (double_distinct hne hr hx), zero_mul]
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  simp only [he, integral_zero]

theorem interior_rotation (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (hk : 4 ≤ k)
    (hy : Apart k (Fin.cons 0 (inversion ∘ x))) (a b : Fin 3) :
    rotation G (Fin.cons i l) 0 a b 4 (Fin.cons 0 (inversion ∘ x)) =
      rotation G (Fin.cons i l) 0 a b k (Fin.cons 0 (inversion ∘ x)) := by
  have h₁ := interior_affine_sub hg hx i l hk hy a b
  have h₂ := interior_affine_sub hg hx i l hk hy b a
  have he : (∫ z, entry G (Fin.cons i l) (Fin.cons 0 (inversion ∘ x)) a b z * band 4 k 0 z) =
      ∫ z, entry G (Fin.cons i l) (Fin.cons 0 (inversion ∘ x)) b a z * band 4 k 0 z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ tsupport (band 4 k 0)
    · obtain ⟨hne, hr⟩ := inside_band hk hz
      rw [entry_symm hg.stress _ (double_distinct hne hr hx)]
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  unfold rotation
  linarith only [h₁, h₂, he]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
