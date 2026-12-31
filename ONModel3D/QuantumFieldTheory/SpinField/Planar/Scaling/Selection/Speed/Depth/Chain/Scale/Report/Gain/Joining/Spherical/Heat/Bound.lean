module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Prediction

/-! The second moment of a prediction is bounded by the radial transfer. -/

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
open Recovery.Strong.Magnetic (info)

variable {G : Reference.Source} {r R t : Spacing} {α : ℝ}
    {X Y : Field 2 → ℝ} {m : ℕ}
    {Z : Field 2 → ℝ}

theorem inner_self (hg : Reference.Generates G Q) (hx : Local r X)
    (hy : Prediction Q R X Y) :
    ⟪(vector hg hx).val,(vector hg hy.local).val⟫ = ‖(vector hg hy.local).val‖ ^ 2 := by
  let μ := Q.toMeasure
  let x := (vector hg hx).val
  let y := (vector hg hy.local).val
  let M := info (band 0 R.val)
  have hm := Recovery.Strong.Magnetic.info_le (band 0 R.val)
  have he : (condExpL2 ℝ ℝ hm x : Lp ℝ 2 μ) = y := by
    apply Lp.ext
    exact ((hx.mem _ 2).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm).trans
      (hy.value.symm.trans (represents hg hy.local).symm)
  have hv : AEStronglyMeasurable[M] y μ :=
    hy.annular.aestronglyMeasurable.congr (represents hg hy.local).symm
  have hp := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm x y hv
  rw [he,real_inner_self_eq_norm_sq] at hp
  exact hp.symm

theorem flow_bound (hy : Prediction Q R X Z) (h : Local r X)
    (s : Data Q K Δ) (hg : Reference.Generates G Q) (hr : r.val = R.val/2 * t.val) (ht : t.val ≤ 1) :
    lpNorm Z 2 Q.toMeasure ≤
      ‖flow (magneticExtension K) Δ t.val (read s hg h)‖ := by
  let d : Spacing := ⟨R.val/2,half_pos R.property⟩
  let F := (vector hg hy.local).val
  have ho : F ∈ Outer s 0 d :=
    Current.Lattice.Unique.regionSpace_le_outer s.products Δ (U := band 0 R.val) 0 d
      (fun _ hu => hu.1) (support_lp hg (hy.local.mem _ 2) hy.annular)
  have hd := crossed s 0 (R := d) hr ht (vector hg h) ⟨F,ho⟩
  let v := flow (magneticExtension K) Δ t.val (read s hg h)
  have he : ‖F‖ ^ 2 ≤ ‖v‖ * ‖F‖ := by
    refine (inner_self hg h hy).symm.le.trans (hd.le.trans ?_)
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (outward_norm s 0 d ⟨F,ho⟩) (norm_nonneg _))
  rw [← toReal_eLpNorm,← Lp.norm_toLp _ (hy.local.mem Q 2)]
  rcases (norm_nonneg F).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (norm_nonneg _)
  rw [sq] at he
  exact le_of_mul_le_mul_right he hp

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
