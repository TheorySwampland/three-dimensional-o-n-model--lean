module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Moment

/-! Pair half powers across the annulus using the exterior first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Heat

open Letter.Packet
open Letter.Packet.Field.Annulus (Local Prediction Track within beyond band fraction shrink shrink_eq shrink_small
  fraction_unit double double_small shrink_double pair_ae)
open Stress.Insertion.Radial (Band UnitRadius flow flow_one flow_mul flow_symm band_invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Packet.Field
open Recovery.Strong.Magnetic (info)

variable {G : Reference.Source} {r R t : Spacing} {α : ℝ}
    {X Y : Field 2 → ℝ} {m : ℕ}
    {p : ℕ}

private def rootPower (p : ℕ) (X : Field 2 → ℝ) (ω : Field 2) :=
  Real.sqrt (|X ω|^p)

private theorem root_mem (h : MemLp X p Q.toMeasure) :
    MemLp (rootPower p X) 2 Q.toMeasure := by
  have hm : AEStronglyMeasurable (rootPower p X) Q.toMeasure :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (h.aestronglyMeasurable.norm.pow p)
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [rootPower,Real.sq_sqrt (pow_nonneg (abs_nonneg _) _)]
  simpa only [Real.norm_eq_abs] using h.integrable_norm_pow'

private theorem root_norm (hp : 0 < p) (h : MemLp X p Q.toMeasure) :
    ‖(root_mem h).toLp _‖ = Real.sqrt (lpNorm X p Q.toMeasure ^ p) := by
  refine ((Real.sqrt_eq_iff_eq_sq (pow_nonneg lpNorm_nonneg _) (norm_nonneg _)).mpr ?_).symm
  have he := Color.moment_eq hp (fun ω => abs_nonneg (X ω))
    (μ := Q.toMeasure) h.aestronglyMeasurable.norm
  rw [lpNorm_fun_abs h.aestronglyMeasurable] at he
  rw [← he,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(root_mem h).coeFn_toLp] with ω hω
  rw [Real.inner_apply,hω,← sq,rootPower,Real.sq_sqrt (pow_nonneg (abs_nonneg _) _)]

theorem absolute (s : Data Q K Δ) (hg : Reference.Generates G Q)
    (hr : r.val = R.val/2 * t.val) {ε C : ℝ} (h : Gap s t ε C)
    (hp : 0 < p) :
    let μ := Q.toMeasure
    ∀ X Y : Field 2 → ℝ, Measurable[info (Annulus.region r)] X →
      Measurable[info (band 0 R.val)] Y → MemLp X p μ → MemLp Y p μ →
      (∫ ω, Real.sqrt (|X ω|^p) * Real.sqrt (|Y ω|^p) ∂μ) ≤
        ε * Real.sqrt (lpNorm Y p μ ^ p) * Real.sqrt (lpNorm X p μ ^ p) +
        C * (∫ ω, Real.sqrt (|Y ω|^p) ∂μ) * Real.sqrt (lpNorm X p μ ^ p) := by
  intro μ
  let d : Spacing := ⟨R.val/2,half_pos R.property⟩
  intro X Y hx hy hX hY
  have hu : Measurable[info (Annulus.region r)] (rootPower p X) := by
    let _ : MeasurableSpace (Field 2) := info (Annulus.region r)
    exact (hx.abs.pow_const _).sqrt
  have hv : Measurable[info (band 0 R.val)] (rootPower p Y) := by
    let _ : MeasurableSpace (Field 2) := info (band 0 R.val)
    exact (hy.abs.pow_const _).sqrt
  have hi := region_le s.products (U := Annulus.region r) 0 r
    (fun _ hz => by rw [sub_zero]; exact hz) (support_lp hg (root_mem hX) hu)
  have ho := Current.Lattice.Unique.regionSpace_le_outer s.products Δ 0 d (U := band 0 R.val)
    (fun _ hz => hz.1) (support_lp hg (root_mem hY) hv)
  have hd := h (R := d) hr _ hi _ ho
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

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
