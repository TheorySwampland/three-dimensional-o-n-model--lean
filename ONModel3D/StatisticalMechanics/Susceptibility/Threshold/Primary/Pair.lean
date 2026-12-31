module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Translate

/-! Two separated magnetic legs tested against the entire low eigenspace.
Translation uses only the spectral cutoff of the dipole. No sphere
representative for a thermal lattice observable is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole
open Planar.Stress Planar.Stress.Insertion.Radial Planar.Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ d e : ℝ} {μ : Crossing.Spectrum}
    {r : Bond.Radial Q Δ μ} {x y : Magnetic r.K Δ}
    (h : Visible r d y) (hg : Geometry r.K Δ)
    (hx : Eigen (magneticExtension r.K) Δ e x) (hl : e ≤ d)
    {v w : Point 2}

include h hg hx hl

/-- Projection on any energy at most the visible energy is independent
of the orientation of a centered dipole. -/
theorem Visible.antipodal (hv : v ≠ 0) (ht : radius v < 1/2) :
    ⟪x,pairAt r.K Δ v (-v)⟫_ℝ = (2 * radius v)^e * ⟪x,base r.K Δ⟫_ℝ := by
  let u := (radius v)⁻¹ • v
  have hp := radius_pos hv
  have hu : radius u = 1 := by
    unfold u
    rw [radius_smul (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  have hd : ⟪x,shot r.K Δ (1/2) unitAxis⟫_ℝ = ⟪x,shot r.K Δ (1/2) u⟫_ℝ := by
    refine sub_eq_zero.mp (read_zero (x := x) (f := fun t => shot r.K Δ t unitAxis -
      shot r.K Δ t u) hl (h.direction_limit hg hu) (fun _ => rfl) ?_)
    filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))]
      with t ht
    rw [inner_sub_right,eigen_shot hg hx axis_unit ht.1 ht.2,
      eigen_shot hg hx hu ht.1 ht.2,mul_sub]
  have he := eigen_shot hg hx hu hp ht
  rw [← hd,shot_axis (by norm_num : (0:ℝ)<1/2) (by norm_num)] at he
  simpa only [u,smul_inv_smul₀ hp.ne',shot,base] using he

private theorem small_pair (hv : v ≠ 0) (ht : radius v < 1/3) (hw : ‖w‖ < 1/3)
    (hp : Good (![v+w,-v+w] : Config 2 2)) :
    ⟪x,pairAt r.K Δ (v+w) (-v+w)⟫_ℝ = (2 * radius v)^e * ⟪x,base r.K Δ⟫_ℝ := by
  have hz : Dose.Neutral.Dipole.shift ![v,-v] w = ![v+w,-v+w] := by funext j; fin_cases j <;> rfl
  have hf : Infrared.Channel.Floor r.K Δ d :=
    fun _ hp hq _ hb => h.profile.cutoff hg hp hq hb
  have he := hf.shifted hg hv ht hw (by rwa [hz]) x (band_mono hl hx.band)
  rw [inner_sub_right,sub_eq_zero] at he
  exact he.trans (h.antipodal hg hx hl hv (ht.trans (by norm_num)))

/-- The same projected coefficient for every separated pair strictly
inside the sphere, including pairs far from the translation chart. -/
theorem Visible.pair {p : Config 2 2} (hp : Good p) :
    ⟪x,pairAt r.K Δ (p 0) (p 1)⟫_ℝ =
      radius (p 0-p 1)^e * ⟪x,base r.K Δ⟫_ℝ := by
  obtain ⟨v,w,hv,rfl⟩ := Dose.Neutral.Fourier.middle hp
  obtain ⟨s,hs,hv',hw'⟩ := Dose.Neutral.Fourier.shrink v w
  have he : s • (![v+w,-v+w] : Config 2 2) = ![s • v + s • w,-(s • v) + s • w] := by
    funext j
    fin_cases j <;> simp [smul_add]
  have hp' := hp.shrink hs.1 hs.2
  rw [he] at hp'
  have hf : flow (magneticExtension r.K) Δ s (pairAt r.K Δ (v+w) (-v+w)) =
      pairAt r.K Δ (s • v + s • w) (-(s • v) + s • w) := by
    rw [pairAt,map_sub,flow_vacuum hg hs,pairAt,traceAt,traceAt,map_smul,map_sum]
    simp only [flow_state hg.conformal hg.bounded hs _ hp,he,energy_eq _ _ hs.1,
      add_sub_add_right_eq_sub,radius_antipodal,radius_smul hs.1.le,← Finset.smul_sum,
      smul_smul]
    rw [mul_left_comm (2:ℝ) s,Real.mul_rpow hs.1.le (mul_pos zero_lt_two (radius_pos hv)).le]
    norm_num only [Nat.cast_ofNat]
    ring_nf
  have ht := flow_symm hg.conformal hg.bounded hs x (pairAt r.K Δ (v+w) (-v+w))
  rw [hx _ hs,real_inner_smul_left,hf,small_pair h hg hx hl (smul_ne_zero hs.1.ne' hv)
    hv' hw' hp',radius_smul hs.1.le,mul_left_comm (2:ℝ) s,
    Real.mul_rpow hs.1.le (mul_pos zero_lt_two (radius_pos hv)).le,mul_assoc] at ht
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_add_right_eq_sub,radius_antipodal]
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hs.1 e).ne' ht

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
