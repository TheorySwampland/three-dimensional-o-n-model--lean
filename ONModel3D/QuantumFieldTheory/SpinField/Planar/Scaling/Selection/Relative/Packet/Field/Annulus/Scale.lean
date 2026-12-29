module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! The sensor pulls tests back by the block width. The magnetic
amplitude cancels the change in the density of each reflected test,
so the same packet represents both radial readings at their own radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Recovery.Strong.Magnetic (info evaluate)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (equal_of_reads atom)
open Recovery.Letter.Restart (wide)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul interaction_radius)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply)
open Stress.Shear.Net.Window (Atom reflected)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {H : Field 2 → ℝ} {r R : Spacing}

theorem scale_info (Δ : ℝ) (m : ℕ) (hr : r.val = (width m:ℝ) * R.val) :
    @Measurable (Field 2) (Field 2) (info (region R)) (info (region r)) (Sensor.D Δ m) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (region R)
  refine Measurable.of_eval fun f => ?_
  let e := (Dilation.space (wide m)).toHomeomorph
  have hc : HasCompactSupport ⇑(Dilation.pull (wide m) f.val) :=
    f.property.1.comp_homeomorph e
  have hs : tsupport ⇑(Dilation.pull (wide m) f.val) ⊆ region R := by
    intro y hy
    have ht := f.property.2 (tsupport_comp_subset_preimage ⇑f.val e.continuous hy)
    change Critical.Interaction.radius ((width m:ℝ) • y) < r.val at ht
    have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
    rw [hr,interaction_radius,radius_smul hw.le,← interaction_radius] at ht
    exact (mul_lt_mul_iff_right₀ hw).mp ht
  exact measurable_const.mul (evaluate hc hs)

theorem Local.scale (h : Local r H) (Δ : ℝ) (m : ℕ)
    (hr : r.val = (width m:ℝ) * R.val) : Local R (H ∘ Sensor.D Δ m) := by
  obtain ⟨B,hB⟩ := h.bounded
  exact ⟨h.inside.comp (scale_info Δ m hr),B,fun _ => hB _⟩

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

private theorem reflected_scale (s : Radial.System Q Δ) (m : ℕ)
    (hr : r.val = (width m:ℝ) * R.val) (b : Atom) :
    reflected s.regular.products Δ 0 r b ∘ Sensor.D Δ m =ᵐ[(normalizedLaw Q).toMeasure]
      reflected s.regular.products Δ 0 R b := by
  have hp := Sensor.preserving s.normalized m
  refine (hp.quasiMeasurePreserving.ae_eq_comp
    (Shear.Net.Law.product_ae s.regular.products ((b.val.invert Δ).place Δ r 0).tests)).trans ?_
  filter_upwards [Shear.Net.Law.product_ae s.regular.products
    ((b.val.invert Δ).place Δ R 0).tests] with ω hω
  refine Eq.trans ?_ hω.symm
  exact Finset.prod_congr rfl fun i _ => scaled_test Δ m hr _ _ ω

theorem Local.read_scale (h : Local r H) (s : Radial.System Q Δ) (m : ℕ)
    (hr : r.val = (width m:ℝ) * R.val) : (h.scale Δ m hr).read s = h.read s := by
  have hp := Sensor.preserving s.normalized m
  let T := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (Sensor.D Δ m) hp
  have hv : ((h.scale Δ m hr).vector s).val = T (h.vector s).val := by
    apply Lp.ext
    exact ((h.scale Δ m hr).represents s).trans
      ((hp.quasiMeasurePreserving.ae_eq_comp (h.represents s)).symm.trans
        (Lp.coeFn_compMeasurePreserving _ hp).symm)
  apply equal_of_reads s.geometry.conformal
  intro w
  have he : reflected s.regular.products Δ 0 R (atom w) =
      T (reflected s.regular.products Δ 0 r (atom w)) :=
    Lp.ext ((Lp.coeFn_compMeasurePreserving _ hp).trans (reflected_scale s m hr _)).symm
  unfold Local.read
  rw [← Radial.inward_inner,← Radial.inward_inner,hv,he,LinearIsometry.inner_map_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
