module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! The Kelvin isometry preserves each open half-space record
and commutes with projection to their common zero-plane record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Stress
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info info_le info_mono evaluate)
open Plane.Projection (operator range inner upper lower)
open Current.Lattice.Unique (regionSpace)
open Stress.Shear.Net.Window (raw)
open Stress.Geometry.Probe (component_compact component_support)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "U" => upper normal 0
local notation "V" => lower normal 0

private theorem region_readable {O : Set (Point 2)} {F : Radial.Ambient Q}
    (hF : F ∈ regionSpace s.regular.products O) :
    AEStronglyMeasurable[info O] F ρ := by
  let L := lpMeas ℝ ℝ (info O) 2 ρ
  have hc : IsClosed (L : Set (Radial.Ambient Q)) :=
    isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := ρ) (info_le _)
  suffices regionSpace s.regular.products O ≤ L from
    mem_lpMeas_iff_aestronglyMeasurable.mp (this hF)
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨a,ha,rfl⟩
  have hp : Measurable[info O] (fun ω : Field 2 => ∏ i, ω (a.tests i)) := by
    let _ : MeasurableSpace (Field 2) := info O
    exact Finset.measurable_prod _ fun i _ =>
      evaluate (component_compact (a.l i) (ha i).1)
        ((component_support _ _).trans (ha i).2)
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  exact hp.stronglyMeasurable.aestronglyMeasurable.congr
    (show ⇑(raw s.regular.products a) =ᵐ[ρ]
      fun ω => ∏ i, ω (a.tests i) from Shear.Net.Law.product_ae _ _).symm

theorem upper_offPole : U ⊆ offPole := by
  intro y hy hy₀
  have h : 0 < y 0 := hy
  have h' : y = 0 := hy₀
  simp only [h',Pi.zero_apply,lt_self_iff_false] at h

theorem lower_offPole : V ⊆ offPole := by
  intro y hy hy₀
  have h : y 0 < 0 := hy
  have h' : y = 0 := hy₀
  simp only [h',Pi.zero_apply,lt_self_iff_false] at h

theorem inversion_upper {y : Point 2} (hy : y ∈ U) : inversion y ∈ U := by
  have h : 0 < y 0 := hy
  have h' : y ≠ 0 := upper_offPole hy
  change 0 < (radius y^2)⁻¹ * y 0
  exact mul_pos (inv_pos.mpr (sq_pos_of_pos (Geometry.radius_pos h'))) h

theorem inversion_lower {y : Point 2} (hy : y ∈ V) : inversion y ∈ V := by
  have h : y 0 < 0 := hy
  have h' : y ≠ 0 := lower_offPole hy
  change (radius y^2)⁻¹ * y 0 < 0
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (sq_pos_of_pos (Geometry.radius_pos h'))) h

theorem invert_upper {F : Punctured s} (hF : AEStronglyMeasurable[info U] F.val ρ) :
    AEStronglyMeasurable[info U] (invertObservation s F).val ρ :=
  region_readable s (invertObservation_region s (fun _ => inversion_upper) upper_offPole F
    (Annulus.region_ae s.regular hF))

theorem invert_lower {F : Punctured s} (hF : AEStronglyMeasurable[info V] F.val ρ) :
    AEStronglyMeasurable[info V] (invertObservation s F).val ρ :=
  region_readable s (invertObservation_region s (fun _ => inversion_lower) lower_offPole F
    (Annulus.region_ae s.regular hF))

theorem invert_shared (m : Markov ρ (info U) (info V) zeroRecord) {F : Punctured s} (hF : AEStronglyMeasurable[zeroRecord] F.val ρ) :
    AEStronglyMeasurable[zeroRecord] (invertObservation s F).val ρ := by
  have hh := (m.shared F.val (Lp.memLp F.val)).mp hF
  exact (m.shared (invertObservation s F).val (Lp.memLp (invertObservation s F).val)).mpr
    ⟨invert_upper s hh.1,invert_lower s hh.2⟩

def fieldForecast (m : Markov ρ (info U) (info V) zeroRecord) (F : Punctured s) : Punctured s := by
  let X := zeroForecast Q F.val
  have hX : AEStronglyMeasurable[zeroRecord] X ρ := range zeroRecord_le F.val
  have hU := ((m.shared X (Lp.memLp X)).mp hX).1
  exact ⟨X,Annulus.region_ae s.regular (hU.mono (info_mono upper_offPole))⟩

theorem invert_inner_swap (F H : Punctured s) :
    ⟪invertObservation s F,H⟫ = ⟪F,invertObservation s H⟫ := by
  calc
    _ = ⟪invertObservation s F,invertObservation s (invertObservation s H)⟫ := by
      rw [invertObservation_twice]
    _ = _ := (invertObservation s).inner_map_map _ _

theorem invert_forecast (m : Markov ρ (info U) (info V) zeroRecord) (F : Punctured s) :
    invertObservation s (fieldForecast s m F) = fieldForecast s m (invertObservation s F) := by
  let A := invertObservation s (fieldForecast s m F)
  let B := fieldForecast s m (invertObservation s F)
  have hA : AEStronglyMeasurable[zeroRecord] A.val ρ :=
    invert_shared s m (range zeroRecord_le _)
  have hB : AEStronglyMeasurable[zeroRecord] B.val ρ := range zeroRecord_le _
  let H := A-B
  have hH : AEStronglyMeasurable[zeroRecord] H.val ρ :=
    (hA.sub hB).congr (Lp.coeFn_sub _ _).symm
  have hKH := invert_shared s m hH
  have hI : ⟪A,H⟫ = ⟪B,H⟫ := by
    calc
      _ = ⟪fieldForecast s m F,invertObservation s H⟫ := invert_inner_swap s _ _
      _ = ⟪F,invertObservation s H⟫ := inner zeroRecord_le F.val hKH
      _ = ⟪invertObservation s F,H⟫ := (invert_inner_swap s _ _).symm
      _ = _ := (inner zeroRecord_le (invertObservation s F).val hH).symm
  have hh : ⟪H,H⟫ = 0 := by
    change ⟪A-B,H⟫ = 0
    rw [inner_sub_left,hI,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
