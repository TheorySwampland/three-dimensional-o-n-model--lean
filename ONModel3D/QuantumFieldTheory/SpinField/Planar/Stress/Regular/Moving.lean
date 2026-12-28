module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-!
# Moving ratios of magnetic units

Two spacings read the same raw two-point function at one lattice
displacement. Its strictly positive continuum value makes it possible
to divide the two readings. This allows the relative spacing to vary.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open QFTInfra.Foundation (Config Point)

variable {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]

theorem tendsto_magnetic_between_meshes
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {a b : ι → Spacing}
    (ha : Tendsto (fun j => (a j).val) F (𝓝 0)) {t : ℝ} (ht : 0 < t)
    (hr : Tendsto (fun j => (b j).val / (a j).val) F (𝓝 t)) :
    Tendsto (fun j => (z (b j)).val / (z (a j)).val) F (𝓝 (t ^ (-Δ))) := by
  have hb : Tendsto (fun j => (b j).val) F (𝓝 0) := by
    have hu := hr.mul ha
    rw [mul_zero] at hu
    exact hu.congr fun j => div_mul_cancel₀ _ (a j).property.ne'
  let y : Config 2 2 := ![rayPoint .diagonal, -rayPoint .diagonal]
  have hy : Function.Injective y := rayPoint_pair_injective .diagonal
  have hyt : Function.Injective (fun i => t • y i) :=
    (smul_right_injective (Point 2) ht.ne').comp hy
  let x (j : ι) := Collision.cell (a j) ∘ y
  have hxa : Tendsto (fun j => position (a j) ∘ x j) F (𝓝 y) := by
    have ha' : Tendsto a F atBot :=
      tendsto_atBot.mpr fun s => (ha.eventually_lt_const s.property).mono fun _ hs => hs.le
    exact tendsto_pi_nhds.mpr fun i => (Collision.tendsto_rounded (y i)).comp ha'
  have hxb : Tendsto (fun j => position (b j) ∘ x j) F (𝓝 (fun i => t • y i)) := by
    refine tendsto_pi_nhds.mpr fun i => (hr.smul (tendsto_pi_nhds.mp hxa i)).congr ?_
    exact fun j => (Magnetic.position_change (a j) (b j) (x j i)).symm
  have hs := spinKernelLimit_of_conformal hν hS h 2
  have h₁ := hs.tendsto ![0, 0] hy ha hxa
  have h₂ := hs.tendsto ![0, 0] hyt hb hxb
  have hp : 0 < K 2 ![0, 0] y :=
    unitTwoPoint_antipodal_pos (rayPoint_ne_zero .diagonal) h.normalization 0
  have he : K 2 ![0, 0] (fun i => t • y i) = (t ^ (-Δ)) ^ 2 * K 2 ![0, 0] y := by
    have he := (h.primary 2 ![0, 0] y hy).1 1 0 t (by simp) ht
    rw [sq, ← Real.rpow_add ht, show -Δ + -Δ = -2 * Δ by ring]
    simpa only [Matrix.one_mulVec, add_zero, Nat.cast_ofNat] using he
  erw [he] at h₂
  have hx := (h₂.div h₁ hp.ne').sqrt
  erw [mul_div_cancel_right₀ _ hp.ne', Real.sqrt_sq (Real.rpow_nonneg ht.le _)] at hx
  apply hx.congr'
  filter_upwards [h₁.eventually_ne hp.ne'] with j hj
  have hx' := (mul_ne_zero_iff.mp hj).2
  simp only [Pi.div_apply, mul_div_mul_right _ _ hx', ← div_pow]
  exact Real.sqrt_sq (div_pos (z (b j)).property (z (a j)).property).le

variable {R : ι → ℕ+} {u : ι → Spacing} {t : ℝ}

theorem ratioMesh_width (u : Spacing) (R : ℕ+) :
    (ratioMesh u R).val * R.val = u.val := by
  rw [ratioMesh, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr R.pos.ne'), mul_one]

omit [F.IsCountablyGenerated] in
theorem tendsto_ratioMesh_moving (hr : Tendsto R F atTop)
    (hu : Tendsto (fun j => (u j).val) F (𝓝 t)) :
    Tendsto (fun j => (ratioMesh (u j) (R j)).val) F (𝓝 0) := by
  have hb : Tendsto (fun j => (inverseWidth (R j)).val) F (𝓝 0) :=
    tendsto_spacing_zero.comp (tendsto_inverseWidth.comp hr)
  simpa only [mul_zero] using! hu.mul hb

omit [F.IsCountablyGenerated] in
theorem tendsto_factor_moving {w : ℕ → ℝ} (hw : Slow w)
    (hr : Tendsto R F atTop) (ht : 0 < t) (hu : Tendsto (fun j => (u j).val) F (𝓝 t)) :
    Tendsto (fun j => w (R j).val / w (resolution (ratioMesh (u j) (R j)))) F (𝓝 1) := by
  have ha := tendsto_ratioMesh_moving hr hu
  have hp := tendsto_resolution_product ha
  have hs : Tendsto (fun j =>
      (resolution (ratioMesh (u j) (R j)) : ℝ) / (R j).val) F (𝓝 t⁻¹) := by
    rw [← one_div]
    refine (hp.div hu ht.ne').congr fun j => ?_
    simp only [Pi.div_apply]
    exact (congrArg (_ / ·) (ratioMesh_width (u j) (R j)).symm).trans
      (mul_div_mul_left _ _ (ratioMesh (u j) (R j)).property.ne')
  simpa only [inv_div_inv, Function.comp_apply] using tendsto_slow_ratio hw.inv
    (tendsto_PNat_val_atTop_atTop.comp hr) (inv_pos.mpr ht) hs

/-- Moving physical widths bounded away from zero also correct the two
magnetic factors. -/
theorem tendsto_splitMagnetic_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hr : Tendsto R F atTop) (ht : 0 < t) (hu : Tendsto (fun j => (u j).val) F (𝓝 t)) :
    Tendsto (fun j => (u j).val ^ (-2 * Δ) *
      ((z (inverseWidth (R j))).val / (z (ratioMesh (u j) (R j))).val) ^ 2) F (𝓝 1) := by
  have ha : Tendsto (fun j => (inverseWidth (R j)).val) F (𝓝 0) :=
    tendsto_spacing_zero.comp (tendsto_inverseWidth.comp hr)
  have hb : Tendsto (fun j =>
      (ratioMesh (u j) (R j)).val / (inverseWidth (R j)).val) F (𝓝 t) :=
    hu.congr fun j => (mul_div_cancel_right₀ _
      (show (inverseWidth (R j)).val ≠ 0 from (inverseWidth (R j)).property.ne')).symm
  have hz := (tendsto_magnetic_between_meshes hν hS h ha ht hb).inv₀
    (Real.rpow_pos_of_pos ht (-Δ)).ne'
  rw [Real.rpow_neg ht.le, inv_inv] at hz
  have hl := (hu.rpow_const (p := -2 * Δ) (Or.inl ht.ne')).mul (hz.pow 2)
  rw [sq (t ^ Δ), ← Real.rpow_add ht Δ Δ, ← Real.rpow_add ht,
    show -2 * Δ + (Δ + Δ) = 0 by ring, Real.rpow_zero] at hl
  simpa only [inv_div] using hl

theorem tendsto_splitRatio_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D) (c : Part)
    (hr : Tendsto R F atTop) (ht : 0 < t) (hu : Tendsto (fun j => (u j).val) F (𝓝 t)) :
    Tendsto (fun j => splitRatio z D Δ c (u j) (R j)) F (𝓝 1) := by
  obtain ⟨_, _, hd⟩ := hD
  have he := (tendsto_splitMagnetic_moving hν hS h hr ht hu).mul
    (tendsto_factor_moving (hd c).2.2.1 hr ht hu)
  rw [mul_one] at he
  exact he

/-- The comparison of the two lattice units is uniform on any compact
set of strictly positive physical widths. -/
theorem tendstoLocallyUniformly_splitRatio (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hD : Calibrated ν Δ B z D) (c : Part) :
    TendstoLocallyUniformly (fun R t => splitRatio z D Δ c t R) (fun _ => 1) atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun t => ?_
  have hu : Tendsto (Prod.snd : ℕ+ × Spacing → Spacing) (atTop ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have he := tendsto_splitRatio_moving hν hS h hD c tendsto_fst t.property (tendsto_subtype_rng.mp hu)
  exact (tendsto_const_nhds.prodMk_nhds he).mono_right (nhds_le_uniformity 1)

/-- The magnetic ratio is locally uniform in dilation even though the
input unit may be discontinuous on every tail. -/
theorem tendstoLocallyUniformly_magnetic_ratio (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    TendstoLocallyUniformly (fun a t => (z (Dilation.mesh t a)).val / (z a).val)
      (fun t => t.val ^ (-Δ)) atBot := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun t => ?_
  have hu : Tendsto (Prod.snd : Spacing × Spacing → Spacing) (atBot ×ˢ 𝓝 t) (𝓝 t) :=
    tendsto_snd
  have ht := tendsto_subtype_rng.mp hu
  have hb : Tendsto (fun j : Spacing × Spacing =>
      (Dilation.mesh j.2 j.1).val / j.1.val) (atBot ×ˢ 𝓝 t) (𝓝 t.val) :=
    ht.congr fun j => (mul_div_cancel_right₀ _ j.1.property.ne').symm
  have he := tendsto_magnetic_between_meshes hν hS h
    (tendsto_spacing_zero.comp tendsto_fst) t.property hb
  exact ((ht.rpow_const (Or.inl t.property.ne')).prodMk_nhds he).mono_right
    (nhds_le_uniformity _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
