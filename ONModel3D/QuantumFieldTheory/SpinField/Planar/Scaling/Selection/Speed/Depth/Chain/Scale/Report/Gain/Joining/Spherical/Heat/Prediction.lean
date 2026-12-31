module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Prediction preserves every radial coordinate, hence also vanishing on any low band. -/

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
open QFTInfra.CFT
open Critical.Interaction hiding radius
open Recovery.Strong.Magnetic (info info_le evaluate)
open Uniqueness.Rank.Radial.Wall.Read (atom)
open Stress.Multiple.Expansion.Window (kelvin_acts placeTest_support placeTest_compact)
open Stress.Geometry.Probe (component_compact component_support)
open Stress.Shear.Net.Window (Atom reflected radial)
open Stress.Geometry (radius_smul interaction_radius)

variable {G : Reference.Source} {r R t : Spacing} {α : ℝ}
    {X Y : Field 2 → ℝ} {m : ℕ}

theorem outer_word (s : Data Q K Δ) (r : Spacing) (b : Atom) :
    AEStronglyMeasurable[info (beyond 0 r.val)]
      (reflected s.products Δ 0 r b) Q.toMeasure := by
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
    change 1 ≤ QFTInfra.Foundation.radius (inversion v)
    rw [Insertion.Radial.inv_radius hn]
    exact (one_lt_inv₀ (by rw [← interaction_radius]; exact Collision.radius_pos hn)).mpr
      (b.property.2 i _ hv) |>.le
  exact hm.aestronglyMeasurable.congr (Filter.EventuallyEq.symm
    (Stress.Shear.Net.Law.product_ae s.products a.tests))

theorem predict (s : Data Q K Δ) (hg : Reference.Generates G Q)
    (hs : Recovery.Separation.Conditional Q
      (within 0 r.val) (beyond 0 r.val) (band 0 r.val))
    (h : Prediction Q r X Y) (hH : Local r X) :
    read s hg h.local = read s hg hH := by
  apply equal_of_reads s.conformal
  intro w
  unfold read
  rw [← inward_inner,← inward_inner]
  let Z := reflected s.products Δ 0 r (atom w)
  have hz := outer_word s r (atom w)
  have he := pair_ae hs h.inside.aestronglyMeasurable hz (hH.mem _ _) (Lp.memLp Z)
  rw [L2.inner_def,L2.inner_def]
  refine (integral_congr_ae ?_).trans (he.trans (integral_congr_ae ?_))
  · filter_upwards [represents hg h.local,h.value] with ω ha hb
    rw [Real.inner_apply,ha,hb,mul_comm]
  filter_upwards [represents hg hH] with ω ha
  rw [Real.inner_apply,ha,mul_comm]

theorem High.predict_scale {s : Data Q K Δ} {hg : Reference.Generates G Q} {h : Local r X}
    (hh : High s hg h α) (m : ℕ)
    (hs : Recovery.Separation.Conditional Q (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (hr : (shrink r m).val ≤ R.val) (hy : Prediction Q R (X ∘ Sensor.D Δ m) Y) :
    High s hg hy.local α := by
  let hx := h.scale Δ m (shrink_eq r m)
  have ht : High s hg hx α := by
    unfold High
    rw [show read s hg hx = _ from read_scale s hg h m (shrink_eq r m)]
    exact hh
  unfold High
  rw [predict s hg hs hy (hx.enlarge hr)]
  exact ht.enlarge hr

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
