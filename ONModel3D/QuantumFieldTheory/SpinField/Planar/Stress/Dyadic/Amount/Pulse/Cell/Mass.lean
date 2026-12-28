module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Box

/-! Change of variables from physical space to sensor coordinates.
The Jacobian is exactly the volume of a mesh cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Critical StatisticalMechanics NonGaussian

namespace Pulse.Cell

variable {N : Nets} {r : ℕ} {ω : Nets.Sample} {i : Nets.Label} {x : Site}

theorem continuous_coordinate (N : Nets) (ω : Nets.Sample) (i : Nets.Label) :
    Continuous (coordinate N ω i) :=
  (N.frame ω.1 i.1).symm.toLinearMap.continuous_on_pi.comp
    (continuous_id.sub continuous_const)

theorem coordinate_map (N : Nets) (ω : Nets.Sample) (i : Nets.Label) :
    volume.map (coordinate N ω i) = ENNReal.ofReal (spacing N i ^ 3) • volume := by
  let L := N.frame ω.1 i.1
  have he : L.intensity = (spacing N i)⁻¹ ^ 3 :=
    Frame.intensity_orthogonal _ (spacing_pos N i) _
  have hs : Frame.intensity L.symm = spacing N i ^ 3 := by
    rw [Frame.intensity, LinearEquiv.det_coe_symm,abs_inv]
    change (L.intensity)⁻¹ = _
    rw [he,← inv_pow,inv_inv]
  let g := fun y : Point 2 => y + -N.point ω i
  have hg := measurePreserving_add_right volume (-N.point ω i)
  rw [show coordinate N ω i = L.symm ∘ g by
    funext y
    simp only [coordinate,Function.comp_apply,g,L,sub_eq_add_neg]]
  rw [← Measure.map_map (Frame.measurable L.symm) hg.measurable,hg.map_eq,Frame.map_volume L.symm,hs]

theorem coordinate_integral (N : Nets) (ω : Nets.Sample) (i : Nets.Label)
    {f : Point 2 → ℝ} (hf : Measurable f) :
    (∫ y, f (coordinate N ω i y)) = spacing N i ^ 3 * ∫ y, f y := by
  have h := spacing_pos N i
  rw [← integral_map (continuous_coordinate N ω i).measurable.aemeasurable
    hf.aestronglyMeasurable, coordinate_map,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

theorem coordinate_integrable (N : Nets) (ω : Nets.Sample) (i : Nets.Label)
    {f : Point 2 → ℝ} (hf : Integrable f) :
    Integrable (fun y => f (coordinate N ω i y)) := by
  have hi : Integrable f (volume.map (coordinate N ω i)) := by
    rw [coordinate_map]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hi.comp_measurable (continuous_coordinate N ω i).measurable

theorem coordinate_volume (N : Nets) (ω : Nets.Sample) (i : Nets.Label)
    {D : ℝ} (hD : 0 ≤ D) :
    volume.real (coordinate N ω i ⁻¹' Rotation.cube D) =
      spacing N i ^ 3 * (2 * D)^3 := by
  have h := spacing_pos N i
  rw [← Rotation.cube_mass hD,Measure.real_def,Measure.real_def,
    ← Measure.map_apply (continuous_coordinate N ω i).measurable (Rotation.cube_measurable _),
    coordinate_map,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (by positivity)]

theorem continuous_density (N : Nets) (ω : Nets.Sample) (i : Nets.Label) :
    Continuous (density N ω i) := by
  simp_rw [show density N ω i = fun y =>
    (Grid.Window.standard N.k N.hk).value (coordinate N ω i y) from funext (density_eq _ _ _)]
  exact (Grid.Window.standard N.k N.hk).smooth.continuous.comp (continuous_coordinate N ω i)

theorem compact_value (W : Grid.Window) : HasCompactSupport W.value :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) W.support

theorem integrable_density (N : Nets) (ω : Nets.Sample) (i : Nets.Label) :
    Integrable (density N ω i) := by
  let W := Grid.Window.standard N.k N.hk
  rw [show density N ω i = fun y => W.value (coordinate N ω i y) from
    funext (density_eq _ _ _)]
  exact coordinate_integrable N ω i
    (W.smooth.continuous.integrable_of_hasCompactSupport (compact_value W))

theorem integrable_density_sq (N : Nets) (ω : Nets.Sample) (i : Nets.Label) :
    Integrable (fun y => density N ω i y ^ 2) := by
  let W := Grid.Window.standard N.k N.hk
  have hs : HasCompactSupport (fun y => W.value y ^ 2) := by
    simp only [sq]
    exact (compact_value W).mul_right
  simp_rw [density_eq]
  exact coordinate_integrable N ω i (f := fun y => W.value y ^ 2)
    ((W.smooth.continuous.pow 2).integrable_of_hasCompactSupport hs)

theorem density_mass (N : Nets) (ω : Nets.Sample) (i : Nets.Label) :
    (∫ y, density N ω i y ^ 2) = spacing N i ^ 3 := by
  let W := Grid.Window.standard N.k N.hk
  simp_rw [density_eq]
  rw [coordinate_integral N ω i (f := fun y => W.value y ^ 2)
    (W.smooth.continuous.pow 2).measurable, Grid.Window.standard_mass, mul_one]

/-- Averaging over disjoint cubes contracts the squared norm, even after
discarding any subset of sites. -/
theorem sum_sq_le_one (N : Nets) (ω : Nets.Sample) (i : Nets.Label) (s : Finset Site) :
    ∑ x ∈ s, phi N ω i x ^ 2 ≤ 1 := by
  let f := density N ω i
  have hi := integrable_density_sq N ω i
  have hu : (∫ y in region s, f y ^ 2) ≤ spacing N i ^ 3 :=
    (setIntegral_le_integral hi (Filter.Eventually.of_forall (fun y => sq_nonneg _))).trans_eq
      (density_mass N ω i)
  rw [region_integral hi] at hu
  have h := spacing_pos N i
  simp_rw [phi,mul_pow,inv_pow,Real.sq_sqrt (pow_nonneg h.le 3)]
  rw [← Finset.mul_sum,inv_mul_le_iff₀ (pow_pos h 3),mul_one]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) hu
  exact square_average ((continuous_density N ω i).comp (continuous_const.add continuous_id))

theorem sum_sq_le (N : Nets) (r : ℕ) (ω : Nets.Sample) (i : Nets.Label) :
    ∑ x ∈ sites N r ω i, phi N ω i x ^ 2 ≤ 1 :=
  sum_sq_le_one N ω i _

section Plateau


open Grid.Window

variable (k : ℕ) (hk : 4 ≤ (k : ℝ))

theorem integral_plateau_sq :
    Integrable (fun y => plateau k hk y ^ 2) := by
  apply ((smooth_plateau k hk).continuous.pow 2).integrable_of_hasCompactSupport
  simp only [sq]
  exact (plateau_compact k hk).mul_right

theorem plateau_mass_le :
    (∫ y, plateau k hk y ^ 2) ≤ ∫ y, plateau k hk y := by
  refine integral_mono (integral_plateau_sq k hk)
    ((smooth_plateau k hk).continuous.integrable_of_hasCompactSupport
      (plateau_compact k hk)) fun y => ?_
  rw [sq]
  refine mul_le_of_le_one_right (plateau_nonneg _ _ _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => (cutoff k hk).nonneg)
    (fun _ _ => (cutoff k hk).le_one)

theorem plateau_mass_lower :
    (2 * (1/2 - (k : ℝ)⁻¹)) ^ 3 ≤ ∫ y, plateau k hk y ^ 2 := by
  let D := 1/2 - (k : ℝ)⁻¹
  have hd : 0 ≤ D := (cutoff k hk).rIn_pos.le
  have hi : (∫ y in Rotation.cube D, plateau k hk y ^ 2) ≤ ∫ y, plateau k hk y ^ 2 :=
    setIntegral_le_integral (integral_plateau_sq k hk)
      (Filter.Eventually.of_forall fun y => sq_nonneg _)
  refine le_trans (le_of_eq ?_) hi
  calc
    _ = ∫ _ : Point 2 in Rotation.cube D, (1 : ℝ) := by
      rw [setIntegral_const,Rotation.cube_mass hd,smul_eq_mul,mul_one]
    _ = _ := by
      refine setIntegral_congr_fun (Rotation.cube_measurable D) fun y hy => ?_
      simp only [plateau_one k hk ((Rotation.mem_cube_iff _ _).mp hy),one_pow]

theorem integral_standard_lower :
    1 - 6 * (k : ℝ)⁻¹ ≤ (∫ y, (standard k hk).value y) ^ 2 := by
  let Q := ∫ y, plateau k hk y ^ 2
  have hq : 0 < Q := plateau_mass k hk
  have h₁ : Q ≤ ∫ y, plateau k hk y := plateau_mass_le k hk
  have h₂ : Q ≤ (∫ y, (standard k hk).value y) ^ 2 := by
    simp only [standard,integral_const_mul,mul_pow,inv_pow]
    rw [Real.sq_sqrt (plateau_mass k hk).le,le_inv_mul_iff₀ hq,← sq]
    exact pow_le_pow_left₀ hq.le h₁ _
  refine le_trans ?_ ((plateau_mass_lower k hk).trans h₂)
  have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hk
  rw [one_div,one_div] at hinv
  have hp : 0 ≤ (k : ℝ)⁻¹ ^ 2 * (12 - 8 * (k : ℝ)⁻¹) :=
    mul_nonneg (sq_nonneg _) (by linarith only [hinv])
  linarith only [hp]

end Plateau

theorem region_contains_density (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1)
    (hf : Full N r ω i) {y : Point 2} (hy : density N ω i y ≠ 0) :
    y ∈ region (sites N r ω i) := by
  have hu : Grid.embed (nearest y) + phase y = y := by
    change embed (nearest y) + (y - embed (nearest y)) = y
    abel
  have hx := sensor_of_support (x := nearest y) (ω := ω) h
    (Height.phase_bound y) (by rw [hu]; exact hy)
  exact mem_region.mpr (mem_sites.mpr ⟨hf _ hx,hx⟩)

theorem sum_phi (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1) (hf : Full N r ω i) :
    ∑ x ∈ sites N r ω i, phi N ω i x =
      (Real.sqrt (spacing N i ^ 3))⁻¹ *
        (spacing N i ^ 3 * ∫ y, (Grid.Window.standard N.k N.hk).value y) := by
  simp only [phi,← Finset.mul_sum]
  rw [← region_integral (integrable_density N ω i)]
  have he : (∫ y in region (sites N r ω i), density N ω i y) = ∫ y, density N ω i y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      Classical.byContradiction fun hp => hy (region_contains_density h hf hp)
  rw [he]
  simp_rw [density_eq]
  rw [coordinate_integral N ω i (Grid.Window.standard N.k N.hk).smooth.continuous.measurable]

theorem sq_sum_phi (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1) (hf : Full N r ω i) :
    (∑ x ∈ sites N r ω i, phi N ω i x) ^ 2 =
      spacing N i ^ 3 * (∫ y, (Grid.Window.standard N.k N.hk).value y) ^ 2 := by
  have hp := pow_pos (spacing_pos N i) 3
  rw [sum_phi h hf,mul_pow,inv_pow,Real.sq_sqrt hp.le,mul_pow,
    sq (spacing N i ^ 3),← mul_assoc,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem region_coordinate_bound (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1) :
    region (sites N r ω i) ⊆ coordinate N ω i ⁻¹'
      Rotation.cube (1/2 + (N.k : ℝ)⁻¹ / 4) := by
  intro y hy
  have hm := coordinate_nearest.mpr (mem_sites.mp (mem_region.mp hy)).2
  have hx : ‖coordinate N ω i (Grid.embed (nearest y))‖ ≤ 1/2 := by
    rw [← phase_of_mem hm]
    exact Height.phase_bound _
  have he := relative_error (i := i) (ω := ω) h (Height.phase_bound y)
  rw [Set.mem_preimage,Rotation.mem_cube_iff]
  have hu : coordinate N ω i y =
      coordinate N ω i (Grid.embed (nearest y)) + (N.frame ω.1 i.1).symm (phase y) := by
    rw [coordinate,coordinate,← map_add, phase,
      show Grid.embed (nearest y) = embed (nearest y) from rfl]
    congr 1
    abel
  rw [hu]
  exact (norm_add_le _ _).trans (add_le_add hx he)

theorem volume_bound (r : ℕ) (ω : Nets.Sample) (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1) :
    ((sites N r ω i).card : ℝ) ≤ spacing N i ^ 3 * (1 + 2 * (N.k : ℝ)⁻¹) := by
  let D := 1/2 + (N.k : ℝ)⁻¹ / 4
  have hd : 0 ≤ D := by unfold D; positivity
  have hf : volume (coordinate N ω i ⁻¹' Rotation.cube D) ≠ ⊤ := by
    rw [← Measure.map_apply (continuous_coordinate N ω i).measurable
      (Rotation.cube_measurable D),coordinate_map,smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rotation.cube_finite _)
  rw [← region_mass]
  refine (measureReal_mono (region_coordinate_bound h) hf).trans ?_
  rw [coordinate_volume N ω i hd]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (spacing_pos N i).le _)
  have hp : 0 ≤ (N.k : ℝ)⁻¹ := by positivity
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) N.hk
  rw [one_div,one_div] at hu
  have h₂ := mul_le_mul_of_nonneg_left hu hp
  have h₃ := mul_le_mul_of_nonneg_left hu (sq_nonneg (N.k : ℝ)⁻¹)
  unfold D
  linarith only [hp,h₂,h₃]

/-- One full sensor sees the uniform vector up to relative squared
mass loss at most twelve divided by the number of sensors per side. -/
theorem sq_sum_ge (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1) (hf : Full N r ω i) :
    (1 - 12 / (N.k : ℝ)) * ((sites N r ω i).card : ℝ) ≤
      (∑ x ∈ sites N r ω i, phi N ω i x) ^ 2 := by
  by_cases hp : 0 ≤ 1 - 12 / (N.k : ℝ)
  · rw [sq_sum_phi h hf]
    refine (mul_le_mul_of_nonneg_left (volume_bound r ω h) hp).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (integral_standard_lower N.k N.hk))
      (pow_nonneg (spacing_pos N i).le 3)
    rw [div_eq_mul_inv]
    have hu : 0 ≤ (N.k : ℝ)⁻¹ := by positivity
    linarith only [hu,sq_nonneg (N.k : ℝ)⁻¹]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (Nat.cast_nonneg _)).trans
    (sq_nonneg _)

end Pulse.Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
