module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Color.Half

/-! Compact radial propagation from a smaller ball to the open
annulus controls a product of two absolute half powers. The two
inputs need only their prescribed integer moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Magnetic (info)
open scoped RealInnerProductSpace

variable {μ : FieldLaw 2} {p : ℕ} {X : Field 2 → ℝ}

private def rootPower (p : ℕ) (X : Field 2 → ℝ) (ω : Field 2) :=
  Real.sqrt (|X ω|^p)

private theorem root_mem (h : MemLp X p μ.toMeasure) :
    MemLp (rootPower p X) 2 μ.toMeasure := by
  have hm : AEStronglyMeasurable (rootPower p X) μ.toMeasure :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (h.aestronglyMeasurable.norm.pow p)
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [rootPower,Real.sq_sqrt (pow_nonneg (abs_nonneg _) _)]
  simpa only [Real.norm_eq_abs] using h.integrable_norm_pow'

private theorem root_norm (hp : 0 < p) (h : MemLp X p μ.toMeasure) :
    ‖(root_mem h).toLp _‖ = Real.sqrt (lpNorm X p μ.toMeasure ^ p) := by
  refine ((Real.sqrt_eq_iff_eq_sq (pow_nonneg lpNorm_nonneg _) (norm_nonneg _)).mpr ?_).symm
  have he := Color.moment_eq hp (fun ω => abs_nonneg (X ω))
    (μ := μ.toMeasure) h.aestronglyMeasurable.norm
  rw [lpNorm_fun_abs h.aestronglyMeasurable] at he
  rw [← he,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(root_mem h).coeFn_toLp] with ω hω
  rw [Real.inner_apply,hω,← sq,rootPower,Real.sq_sqrt (pow_nonneg (abs_nonneg _) _)]

variable {Q : FieldLaw 2} {Δ : ℝ} {r R t : Spacing}

theorem absolute (s : Radial.System Q Δ) (hr : r.val = R.val/2 * t.val) (ht : t.val < 1)
    (hp : 0 < p) (ε : ℝ) (he : 0 < ε) :
    let μ := (normalizedLaw Q).toMeasure
    ∃ C ≥ (0:ℝ), ∀ X Y : Field 2 → ℝ, Measurable[info (region r)] X →
      Measurable[info (band 0 R.val)] Y → MemLp X p μ → MemLp Y p μ →
      (∫ ω, Real.sqrt (|X ω|^p) * Real.sqrt (|Y ω|^p) ∂μ) ≤
        ε * Real.sqrt (lpNorm Y p μ ^ p) * Real.sqrt (lpNorm X p μ ^ p) +
        C * (∫ ω, Real.sqrt (|Y ω|^p) ∂μ) * Real.sqrt (lpNorm X p μ ^ p) := by
  intro μ
  let d : Spacing := ⟨R.val/2,half_pos R.property⟩
  obtain ⟨C,hC,h⟩ := Radial.gap s 0 (R := d) hr ht ε he
  refine ⟨C,hC,fun X Y hx hy hX hY => ?_⟩
  have hu : Measurable[info (region r)] (rootPower p X) := by
    let _ : MeasurableSpace (Field 2) := info (region r)
    exact (hx.abs.pow_const _).sqrt
  have hv : Measurable[info (band 0 R.val)] (rootPower p Y) := by
    let _ : MeasurableSpace (Field 2) := info (band 0 R.val)
    exact (hy.abs.pow_const _).sqrt
  have hi := Radial.support_lp s.regular (x := 0) (r := r.val) (U := region r)
    (fun _ hz => by rw [sub_zero]; exact hz) (root_mem hX) hu
  have ho := outer s (x := 0) (r := d) (U := band 0 R.val)
    (fun _ hz => hz.1) (root_mem hY) hv
  have hd := h _ hi _ ho
  have h₁ : (∫ ω, |(root_mem hY).toLp _ ω| ∂μ) = ∫ ω, Real.sqrt (|Y ω|^p) ∂μ := by
    apply integral_congr_ae
    filter_upwards [(root_mem hY).coeFn_toLp] with ω hω
    rw [hω,rootPower,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [root_norm hp hX,root_norm hp hY,h₁] at hd
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hd)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(root_mem hX).coeFn_toLp,(root_mem hY).coeFn_toLp] with ω hx' hy'
  simp only [Real.inner_apply,hx',hy',rootPower]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
