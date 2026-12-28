module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Potter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Upper
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Arm

/-!
# Two-sided magnetic estimates down to one lattice site
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement


open Critical Critical.Interaction Scaling Filter
open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

private theorem transfer_lower {B D w r v u z ρ y p : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hw : 0 < w) (hr : 0 < r)
    (hv : 0 < v) (hu : 0 < u) (hρ : 0 ≤ ρ)
    (hb : r^3 ≤ (B * v)^2 * ρ) (hd : v ≤ D * u ^ (p/2) * z)
    (hy : w * (ρ / r^3) ≤ y) :
    w / (B^2 * D^2) * u^(-p) ≤ z^2 * y := by
  have hi : 1 ≤ (B * v)^2 * (ρ / r^3) := by
    rw [← mul_div_assoc,one_le_div (by positivity)]
    exact hb
  have hp : (u^(p/2))^2 = u^p := by
    rw [← Real.rpow_mul_natCast hu.le]
    rw [Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [Real.rpow_neg hu.le, ← div_eq_mul_inv, div_div,
    div_le_iff₀ (by positivity)]
  calc
    w ≤ w * ((B*v)^2 * (ρ/r^3)) := le_mul_of_one_le_right hw.le hi
    _ = B^2 * v^2 * (w * (ρ/r^3)) := by ring
    _ ≤ B^2 * (D * u^(p/2) * z)^2 * y :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hd _) (sq_nonneg B))
        hy (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow D,hp]
      ring

/-- At every radius of physical size at most one the density in the
limiting magnetic unit has a positive lower power, uniform inside the box. -/
theorem magnetic_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 2*Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in (atBot : Filter Spacing),
      ∀ r : ℕ, 1 ≤ r → a.val * (r:ℝ) ≤ 1 → ∀ x ∈ box r,
        c * (a.val * (r:ℝ))^(-p) ≤ (z a).val^2 * twoPoint ν x := by
  obtain ⟨η,L,hη,hL,hg⟩ := strict_regular hν hS h
  obtain ⟨w,hw,hx⟩ := Scaling.Record.Axis.density_lower hν
    (show 1 ≤ 3/2+η by linarith only [hη]) hL hg 3
  obtain ⟨B,hB,hb⟩ := all_units hν hS h
  obtain ⟨D,hD,hd⟩ := SmallWindow.width_unit_bound hν hS h
    (q := p/2) (by positivity) (by linarith only [hp'])
  refine ⟨w / (B^2*D^2), by positivity, ?_⟩
  filter_upwards [hd] with a ha
  intro r hr hR x hxr
  let r' : ℕ+ := ⟨r,hr⟩
  have hp₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hu := (hx r hr).trans (Charge.twoPoint_axis_le hν (Charge.Cube.l1_le hxr))
  exact transfer_lower hB hD hw hp₀ (z (inverseWidth r')).property (mul_pos a.property hp₀)
    (Threshold.boxSum_pos hν r).le (hb r') (ha r' hR) hu

/-- The opposite estimate is uniform over the exterior of the box,
without restricting the distance of the other point from above. -/
theorem magnetic_upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {p : ℝ} (hp : 2*Δ < p) (hp' : p < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing),
      ∀ r : ℕ, 1 ≤ r → a.val * (r:ℝ) ≤ 1 → ∀ x ∉ box r,
        (z a).val^2 * twoPoint ν x ≤ C * (a.val * (r:ℝ))^(-p) := by
  obtain ⟨L,hL,hl⟩ := SmallWindow.box_density_bound hν hS h hp hp'
  have hd := pointDecayConstant_pos
  refine ⟨pointDecayConstant * L,by positivity,?_⟩
  filter_upwards [hl] with a ha
  intro r hr hR x hx
  have hu := (Threshold.twoPoint_le_axial_of_notMem hν hx).trans (Threshold.axial_upper hν hr)
  rw [mul_div_assoc] at hu
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha r hr hR) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
