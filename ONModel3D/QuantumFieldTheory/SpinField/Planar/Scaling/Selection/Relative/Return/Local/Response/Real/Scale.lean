module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Scale

/-! Dilation acts on the full moment by the product of cubic powers.
All insertions are realized in the same field at a common aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Insertion.Radial (Eigen flow UnitRadius)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "b" => (width m:ℝ)

open Recovery.Strong.Magnetic (info)

/-- A joint moment in the normalized field. -/
def fieldIntegral (F : Fin q → Radial.Ambient Q) : ℝ := ∫ ω, ∏ i, F i ω ∂μ

theorem field_pair (F : Fin q → Radial.Ambient Q) (i : Fin q) (Y : Radial.Ambient Q)
    (hY : ⇑Y =ᵐ[μ] (fun ω => ∏ j ∈ univ.erase i, F j ω)) :
    fieldIntegral F = ⟪F i,Y⟫ := by
  rw [fieldIntegral,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hY] with ω hω
  rw [Real.inner_apply,hω]
  exact (mul_prod_erase _ (fun j => F j ω) (mem_univ i)).symm

theorem field_record {ι : Type*} {U : Set (Point 2)} {J : Finset ι}
    (F : ι → Radial.Ambient Q) (hF : ∀ i ∈ J, AEStronglyMeasurable[info U] (F i) μ)
    {Y : Radial.Ambient Q} (hY : ⇑Y =ᵐ[μ] (fun ω => ∏ i ∈ J, F i ω)) :
    AEStronglyMeasurable[info U] Y μ := by
  suffices h : AEStronglyMeasurable[info U] (fun ω => ∏ i ∈ J, F i ω) μ from h.congr hY.symm
  clear hY
  induction J using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact aestronglyMeasurable_const
  | @insert i J hi ih =>
    simp only [prod_insert hi]
    exact (hF i (mem_insert_self ..)).mul (ih fun j hj => hF j (mem_insert_of_mem hj))

variable (u : Radial.System Q Δ) (h : Vertex.Joint Q)

/-- The moment of the given physical radial insertions. -/
def insertionMoment (z : Fin q → space Q Δ) (x : Fin q → Point 2) (R : Spacing) : ℝ :=
  fieldIntegral (fun i => Vertex.insertion u h (z i) (x i) R)

theorem fieldIntegral_smul (F : Fin q → Radial.Ambient Q) (c : Fin q → ℝ) :
    fieldIntegral (fun i => c i • F i) = (∏ i, c i) * fieldIntegral F := by
  rw [fieldIntegral,fieldIntegral,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (F i)] with ω hω
  simp only [hω,Pi.smul_apply,smul_eq_mul,prod_mul_distrib]

theorem fieldIntegral_place (a : Spacing) (F : Fin q → Radial.Ambient Q) :
    fieldIntegral (fun i => Vertex.place u 0 a (F i)) = fieldIntegral F := by
  let φ := Vertex.affine Δ 0 a
  have hp := Vertex.preserving u 0 a
  let f := fun ω => ∏ i, F i ω
  have hf : AEStronglyMeasurable f ((μ).map φ) := by
    rw [show (μ).map φ = μ from hp.map_eq]
    exact Finset.aestronglyMeasurable_fun_prod _ fun i _ => (Lp.memLp _).aestronglyMeasurable
  have hmap := integral_map hp.measurable.aemeasurable hf
  rw [hp.map_eq] at hmap
  refine Eq.trans (integral_congr_ae ?_) hmap.symm
  filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_compMeasurePreserving (F i) hp] with ω hω
  exact prod_congr rfl fun i _ => hω i

theorem insertionMoment_scale (z : Fin q → space Q Δ) (x : Fin q → Point 2) (a R : Spacing) :
    a.val^(3*q) * insertionMoment u h z (fun i => a.val • x i) (Dilation.mesh a R) =
      insertionMoment u h z x R := by
  have ht := fieldIntegral_place u a (fun i => Vertex.insertion u h (z i) (x i) R)
  simp only [Vertex.scale_insertion,fieldIntegral_smul,prod_const,card_univ,Fintype.card_fin] at ht
  rw [pow_mul]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
