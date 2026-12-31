module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Reading

/-! Dilation of the law transports the whole reflected reading. -/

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
open Uniqueness.Rank.Radial.Wall.Read (atom)
open Recovery.Letter.Restart (wide)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply)
open Stress.Shear.Net.Window (Atom reflected)

variable {G : Reference.Source} {r R t : Spacing} {α : ℝ}
    {X Y : Field 2 → ℝ} {m : ℕ}

private theorem scaled_test (Δ : ℝ) (m : ℕ) (hr : r.val = (width m:ℝ) * R.val)
    (i : Fin 2) (f : RealTest) (ω : Field 2) :
    Sensor.D Δ m ω (componentTest (N := 2) i (placeTest Δ r 0 f)) =
      ω (componentTest (N := 2) i (placeTest Δ R 0 f)) := by
  let w := (width m:ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (width_pos m)
  change w^3 / w^Δ * ω (Dilation.pull (wide m)
      (componentTest (N := 2) i (placeTest Δ r 0 f))) = _
  rw [← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change (w^3 / w^Δ) • (placeTest Δ r 0 f (w • x) • EuclideanSpace.single i (1:ℝ)) =
    placeTest Δ R 0 f x • EuclideanSpace.single i (1:ℝ)
  rw [smul_smul,placeTest_apply,placeTest_apply,sub_zero,sub_zero]
  change ((w^3 / w^Δ) * (r.val ^ (Δ-3) * f (r.val⁻¹ • w • x))) • _ =
    (R.val ^ (Δ-3) * f (R.val⁻¹ • x)) • _
  rw [← mul_assoc,hr,smul_smul,mul_inv_rev,mul_assoc (R.val⁻¹),inv_mul_cancel₀ hw.ne',mul_one,
    Real.mul_rpow hw.le R.property.le,← mul_assoc]
  have he : w^3 / w^Δ * w^(Δ-3) = 1 := by
    rw [Real.rpow_sub hw,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,
      div_mul_div_cancel₀ (Real.rpow_pos_of_pos hw Δ).ne',div_self (pow_ne_zero _ hw.ne')]
  rw [he,one_mul]

private theorem reflected_scale (s : Data Q K Δ) (m : ℕ)
    (hr : r.val = (width m:ℝ) * R.val) (b : Atom) :
    reflected s.products Δ 0 r b ∘ Sensor.D Δ m =ᵐ[Q.toMeasure]
      reflected s.products Δ 0 R b := by
  have hp := Sensor.preserving s.covariance m
  refine (hp.quasiMeasurePreserving.ae_eq_comp
    (Shear.Net.Law.product_ae s.products ((b.val.invert Δ).place Δ r 0).tests)).trans ?_
  filter_upwards [Shear.Net.Law.product_ae s.products
    ((b.val.invert Δ).place Δ R 0).tests] with ω hω
  refine Eq.trans ?_ hω.symm
  exact Finset.prod_congr rfl fun i _ => scaled_test Δ m hr _ _ ω

theorem read_scale (s : Data Q K Δ) (hg : Reference.Generates G Q) (h : Local r X) (m : ℕ)
    (hr : r.val = (width m:ℝ) * R.val) : read s hg (h.scale Δ m hr) = read s hg h := by
  have hp := Sensor.preserving s.covariance m
  let T := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (Sensor.D Δ m) hp
  have hv : (vector hg (h.scale Δ m hr)).val = T (vector hg h).val := by
    apply Lp.ext
    exact (represents hg (h.scale Δ m hr)).trans
      ((hp.quasiMeasurePreserving.ae_eq_comp (represents hg h)).symm.trans
        (Lp.coeFn_compMeasurePreserving _ hp).symm)
  apply equal_of_reads s.conformal
  intro w
  have he : reflected s.products Δ 0 R (atom w) =
      T (reflected s.products Δ 0 r (atom w)) :=
    Lp.ext ((Lp.coeFn_compMeasurePreserving _ hp).trans (reflected_scale s m hr _)).symm
  unfold read
  rw [← inward_inner,← inward_inner,hv,he,LinearIsometry.inner_map_map]

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
