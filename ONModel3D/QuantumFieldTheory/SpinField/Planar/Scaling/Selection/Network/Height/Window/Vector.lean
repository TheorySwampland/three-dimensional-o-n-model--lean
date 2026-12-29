module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Table
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Cylinder

/-! Bounded magnetic readings as vectors of the radial space. Windows in any small ball, or in the
exterior of the unit ball, already separate all radial vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Radial
open Letter.Packet.Field.Plane (chamber remote chamber_mem remote_mem)
open Recovery.Layer.Match.Sphere (unit)
open Uniqueness.Rank.Radial.Wall.Read (space atom equal_of_reads)
open Uniqueness.Rank.Radial.Projection (Separates)
open Stress.Shear.Net.Window (radial placed reflected)
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open scoped RealInnerProductSpace

theorem ambient_lp (Q : FieldLaw 2) {V : Set (Point 2)} (X : readings V) :
    MemLp X.val 2 (normalizedLaw Q).toMeasure := memLp X _ measurable_id

def ambient (Q : FieldLaw 2) (V : Set (Point 2)) : readings V →ₗ[ℝ] Ambient Q where
  toFun X := (ambient_lp Q X).toLp X.val
  map_add' X Y := MemLp.toLp_add (ambient_lp Q X) (ambient_lp Q Y)
  map_smul' c X := MemLp.toLp_const_smul c (ambient_lp Q X)

theorem ambient_ae (Q : FieldLaw 2) {V : Set (Point 2)} (X : readings V) :
    ⇑(ambient Q V X) =ᵐ[(normalizedLaw Q).toMeasure] X.val :=
  (ambient_lp Q X).coeFn_toLp

theorem ambient_reads (Q : FieldLaw 2) {V : Set (Point 2)} (X : readings V) :
    AEStronglyMeasurable[info V] (ambient Q V X) (normalizedLaw Q).toMeasure :=
  X.property.1.stronglyMeasurable.aestronglyMeasurable.congr (ambient_ae Q X).symm

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) {c : Spacing}

include s in
theorem inner_mem (hc : c.val ≤ 1) (X : readings (chamber 0 c)) :
    ambient Q _ X ∈ interior Q 0 unit :=
  Stress.Shear.Net.Law.localSpace_mono _ _ hc ((chamber_mem s 0 c _).mpr (ambient_reads Q X))

theorem outer_mem (Y : readings (remote 0 unit)) : ambient Q _ Y ∈ exterior s 0 unit :=
  (remote_mem s 0 unit _).mpr (ambient_reads Q Y)

/-- The state of a reading in a ball, on the unit sphere. -/
def inner (hc : c.val ≤ 1) : readings (chamber 0 c) →ₗ[ℝ] space Q Δ :=
  (inward s 0 unit).toLinearMap.comp ((ambient Q _).codRestrict _ (inner_mem s hc))

/-- The reflected state of a reading outside the unit ball. -/
def outer : readings (remote 0 unit) →ₗ[ℝ] space Q Δ :=
  (outward s 0 unit).toLinearMap.comp ((ambient Q _).codRestrict _ (outer_mem s))

theorem pair (hc : c.val ≤ 1) (X : readings (chamber 0 c)) (Y : readings (remote 0 unit)) :
    ⟪outer s Y,inner s hc X⟫ = ⟪ambient Q _ Y,ambient Q _ X⟫ := by
  rw [real_inner_comm,real_inner_comm (ambient Q _ X)]
  exact (pairing s 0 unit ⟨_,inner_mem s hc X⟩ ⟨_,outer_mem s Y⟩).symm

private theorem extend {V : Set (Point 2)} {E : Submodule ℝ (Ambient Q)}
    (hE : ∀ F : Ambient Q, F ∈ E ↔ AEStronglyMeasurable[info V] F (normalizedLaw Q).toMeasure)
    (T : E →L[ℝ] space Q Δ) {x : space Q Δ}
    (h : ∀ X : readings V, ∀ hX : ambient Q V X ∈ E, ⟪T ⟨_,hX⟩,x⟫ = 0) (F : E) :
    ⟪T F,x⟫ = 0 := by
  have hc : IsClosed {F : E | ⟪T F,x⟫ = 0} :=
    isClosed_eq (T.continuous.inner continuous_const) continuous_const
  let A := {F : E | ∃ X : readings V, ambient Q V X = F.val}
  refine (hc.closure_subset_iff (s := A)).mpr ?_ (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  · rintro ⟨F,hF⟩ ⟨X,rfl⟩
    exact h X hF
  · obtain ⟨H,hH,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate ((hE F.val).mp F.property) hε
    let X : readings V := ⟨H,cylinder_mem hH⟩
    have he : ambient Q V X = Thermal.Bond.probe (normalizedLaw Q) H :=
      Lp.ext ((ambient_ae Q X).trans
        (BoundedContinuousFunction.coeFn_toLp 2 (normalizedLaw Q).toMeasure ℝ H).symm)
    refine ⟨⟨_,(hE _).mpr (ambient_reads Q X)⟩,⟨X,rfl⟩,?_⟩
    change dist F.val (ambient Q V X) < ε
    rwa [he]

theorem inner_separates (hc : c.val ≤ 1) : Separates ⊤ (inner s hc) := by
  intro x _ hx
  let T := (inward s 0 unit).comp ((Submodule.inclusion
    (Stress.Shear.Net.Law.localSpace_mono (normalizedLaw Q) 0 hc)).mkContinuous 1 (fun F => by
      rw [one_mul]
      exact le_rfl))
  have h := extend (chamber_mem s 0 c) T (x := x) fun X _ => hx X
  have hu : UnitRadius c.val := ⟨c.property,hc⟩
  have hz : flow (magneticExtension (normalizedKernel Q)) Δ c.val x = 0 := by
    apply equal_of_reads s.geometry.conformal
    intro w
    have hp : placed s.regular.products Δ 0 c (atom w) ∈ interior Q 0 c := by
      change _ ∈ Stress.Shear.Net.localSpace (normalizedLaw Q) 0 c.val
      rw [Stress.Shear.Net.Window.placed_total s.regular s.moments Δ 0 c]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨atom w,rfl⟩)
    have hn := nested s 0 (r := c) (R := unit) (t := c) (one_mul _).symm hc ⟨_,hp⟩
    have he : T ⟨_,hp⟩ = flow (magneticExtension (normalizedKernel Q)) Δ c.val
        (radial (normalizedKernel Q) Δ (atom w).val) := by
      rw [← inward_single s 0 c ⟨_,hp⟩ (atom w) rfl]
      exact hn
    have hh := h ⟨_,hp⟩
    rw [he,flow_symm s.geometry.conformal s.geometry.bounded hu] at hh
    rw [real_inner_comm,hh,inner_zero_left]
  have hl : c.val = Real.exp (-(-Real.log c.val)) := by rw [neg_neg,Real.exp_log c.property]
  rw [hl] at hz
  exact Thermal.Dose.Sphere.zero s.geometry.conformal s.geometry.bounded
    (neg_nonneg.mpr (Real.log_nonpos c.property.le hc)) hz

theorem outer_separates : Separates ⊤ (outer s) := by
  intro x _ hx
  have h := extend (remote_mem s 0 unit) (outward s 0 unit) (x := x) fun X _ => hx X
  apply equal_of_reads s.geometry.conformal
  intro w
  have hp : reflected s.regular.products Δ 0 unit (atom w) ∈ exterior s 0 unit :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨atom w,rfl⟩)
  have he : outward s 0 unit ⟨_,hp⟩ = radial (normalizedKernel Q) Δ (atom w).val := by
    apply equal_of_reads s.geometry.conformal
    intro v
    have hv : placed s.regular.products Δ 0 unit (atom v) ∈ interior Q 0 unit := by
      change _ ∈ Stress.Shear.Net.localSpace (normalizedLaw Q) 0 unit.val
      rw [Stress.Shear.Net.Window.placed_total s.regular s.moments Δ 0 unit]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨atom v,rfl⟩)
    have hh := pairing s 0 unit ⟨_,hv⟩ ⟨_,hp⟩
    rw [inward_single s 0 unit ⟨_,hv⟩ (atom v) rfl] at hh
    rw [real_inner_comm,← hh,← cross s 0 unit (atom v) (atom w),real_inner_comm]
  have hh := h ⟨_,hp⟩
  rw [he] at hh
  rw [real_inner_comm,hh,inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
