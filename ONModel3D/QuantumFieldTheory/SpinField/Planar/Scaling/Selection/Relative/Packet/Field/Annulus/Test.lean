module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! The reflected test of every magnetic word lies strictly
outside the prescribed radius. Replacing a field observable by
the prediction on the intervening annulus therefore preserves its
entire radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT Stress
open Critical.Interaction hiding radius
open Recovery.Strong.Magnetic (info info_le evaluate)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (equal_of_reads atom)
open Stress.Multiple.Expansion.Window (kelvin_acts placeTest_support placeTest_compact)
open Stress.Geometry.Probe (component_compact component_support)
open Stress.Shear.Net.Window (Atom reflected radial)
open Stress.Geometry (radius_smul interaction_radius)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {H Y : Field 2 → ℝ} {r : Spacing}

theorem outer_word (s : Radial.System Q Δ) (r : Spacing) (b : Atom) :
    AEStronglyMeasurable[info (beyond 0 r.val)]
      (reflected s.regular.products Δ 0 r b) (normalizedLaw Q).toMeasure := by
  let a := (b.val.invert Δ).place Δ r 0
  have hm : Measurable[info (beyond 0 r.val)]
      (fun ω : Field 2 => ∏ i, ω (a.tests i)) := by
    let _ : MeasurableSpace (Field 2) := info (beyond 0 r.val)
    refine Finset.measurable_prod _ fun i _ => evaluate
      (component_compact (a.l i) (placeTest_compact Δ r 0 ((b.property.1.invert Δ).compact i)))
      ((component_support (a.l i) (a.f i)).trans ?_)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := placeTest_support Δ r 0 ((b.property.1.invert Δ).compact i) hz
    obtain ⟨v,hv,rfl⟩ := (kelvin_acts Δ).support (b.property.1 i) hy
    change r.val ≤ Critical.Interaction.radius (r.val • UniqueCFT.Kelvin.inv v + 0 - 0)
    rw [add_zero,sub_zero,interaction_radius,radius_smul r.property.le]
    refine le_mul_of_one_le_right r.property.le ?_
    have hn := (b.property.1 i).nonzero hv
    change 1 ≤ radius (inversion v)
    rw [Insertion.Radial.inv_radius hn]
    exact (one_lt_inv₀ (by rw [← interaction_radius]; exact Collision.radius_pos hn)).mpr
      (b.property.2 i _ hv) |>.le
  exact hm.aestronglyMeasurable.congr (Filter.EventuallyEq.symm
    (Stress.Shear.Net.Law.product_ae s.regular.products a.tests))

structure Prediction (μ : FieldLaw 2) (r : Spacing) (X Y : Field 2 → ℝ) : Prop where
  inside : Measurable[info (within 0 r.val)] X
  annular : Measurable[info (band 0 r.val)] Y
  bounded : ∃ C, ∀ ω, |Y ω| ≤ C
  value : Y =ᵐ[μ.toMeasure] μ.toMeasure[X|info (band 0 r.val)]

variable {μ : FieldLaw 2}

theorem Prediction.local (h : Prediction μ r H Y) : Local r Y := by
  refine ⟨h.annular.mono (Recovery.Strong.Magnetic.info_mono ?_) le_rfl,h.bounded⟩
  intro y hy
  change Critical.Interaction.radius y < r.val
  simpa only [sub_zero] using hy.2

theorem Prediction.read (s : Radial.System Q Δ)
    (hs : Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 r.val) (beyond 0 r.val) (band 0 r.val))
    (h : Prediction (normalizedLaw Q) r H Y) (hH : Local r H) :
    h.local.read s = hH.read s := by
  apply equal_of_reads s.geometry.conformal
  intro w
  unfold Local.read
  rw [← Radial.inward_inner,← Radial.inward_inner]
  let Z := reflected s.regular.products Δ 0 r (atom w)
  have hz := outer_word s r (atom w)
  have he := pair_ae hs h.inside.aestronglyMeasurable hz (hH.mem _ _) (Lp.memLp Z)
  rw [L2.inner_def,L2.inner_def]
  refine (integral_congr_ae ?_).trans (he.trans (integral_congr_ae ?_))
  · filter_upwards [h.local.represents s,h.value] with ω ha hb
    rw [Real.inner_apply,ha,hb,mul_comm]
  filter_upwards [hH.represents s] with ω ha
  rw [Real.inner_apply,ha,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
