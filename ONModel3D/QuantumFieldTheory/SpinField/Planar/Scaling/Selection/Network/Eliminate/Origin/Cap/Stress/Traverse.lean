module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Idle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Power

/-! The trajectory and its lattice approximants use a common stress
budget at every wall radius. Only the law enters the choice of budget. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Equator.Rigid (Measured axialUnit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2}

open Mobius Mobius.Table
open Equator.Law (dimension)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (ready)
open Planar.Stress.Fixed (Observable)
open Selection.Letter.Packet.Field.Radial (of_measured)

theorem travels (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F)
    (hp : p ≠ 0) (hw : Measured ν F p) (Q : FieldLaw 2) (hQ : Q ∈ clusterLaws ν F p) :
    ∃ L ≥ (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ ρ : ℝ in atTop, ∀ R : Spacing, Travels hν F p Q R L M ρ := by
  obtain ⟨T,hT⟩ := exists_stress hν hF hp hw hQ
  obtain ⟨W,κ,M,δ,hw'⟩ := exists_templates hν hF hp hw hQ hT
  obtain ⟨L,hL,hm⟩ := Cap.Flow.moves (ν := ν) (S := F) (z := axialUnit hν)
  have hb := Window.budget_pos hw'.size.2.2.1
  refine ⟨L,hL.le,Window.budget M,hb.le,?_⟩
  filter_upwards [hm,ready,eventually_gt_atTop (8192:ℝ)] with ρ hmove hrdy hρ R
  intro r hr hl X P hP hprice
  let Y : ℕ → Observable := fun i => (X i).val
  have hv : Vanishing (sampleMesh R ∘ r) := (vanishing R).comp hr
  let m : Mesh ν F p Q R.val :=
    ⟨sampleMesh R ∘ r,r,fun i => Collision.cell (sampleMesh R (r i)),hv,hl,
      (radius_limit R).comp hr,tracks_cell hv _⟩
  have hY : Input m Y P := ⟨.of_forall (fun i => (X i).property.1),
    .of_forall (fun i => (X i).property.2),hprice⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨K,Λ,hΛ⟩ := exists_carrier hν hF hp hQ R.property hP hY hU
  have hΔ : 0 ≤ dimension p Q :=
    (show (0:ℝ) ≤ 1/2 by norm_num).trans
      (Equator.Law.dimension_coarse hν hF hp ⟨hQ,hw.fixed hν hF hp hQ⟩).1
  have S : Scene hν (of_measured hν hF hp hw hQ) T W κ M δ m Y U K Λ :=
    ⟨hF,hp,hw,hQ,(hw.primary hν hF hp hQ).2.1,hΔ,R.property,hT,hw',hΛ⟩
  intro ι _ A hA hsep hout
  have ha : Curve.Starts R.val ρ A := ⟨hA,hsep,hout⟩
  obtain ⟨G,hG⟩ := Curve.realize S hU hP hY hρ hrdy ha
  exact hmove hb.le hr (fun i => (X i).property) ⟨G,fun u hu _ => hG u hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
