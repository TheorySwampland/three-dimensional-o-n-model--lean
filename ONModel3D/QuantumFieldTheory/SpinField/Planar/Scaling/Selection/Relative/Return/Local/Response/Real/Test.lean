module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Test finitely many physical observations against a single magnetic
word. Both adjoining another word and adjoining a new observation are
pairings with the same square-integrable product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Plane.Vertex (offPole Punctured invertObservation within_good good_within)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen fixedEigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Insertion.Radial (Eigen Lowest)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within regionSpace raw_mem)
open Recovery.Strong.Magnetic (info info_mono)
open scoped Classical RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {q : ℕ} (u : Radial.System Q Δ)

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "obs" => raw u.regular.products

open Stress.Geometry.Probe (component_compact component_support)
open Recovery.Strong.Magnetic (evaluate)

def withWord (F : Fin q → Radial.Ambient Q) (J : Finset (Fin q)) (a : Block) : ℝ :=
  ∫ ω, (∏ i ∈ J, F i ω) * a.value ω ∂μ

def RepresentsProduct (F : Fin q → Radial.Ambient Q) (J : Finset (Fin q)) (a : Block)
    (X : Radial.Ambient Q) : Prop :=
  ⇑X =ᵐ[μ] (fun ω => (∏ i ∈ J, F i ω) * a.value ω)

variable {F : Fin q → Radial.Ambient Q} {J : Finset (Fin q)} {a : Block}
    {X : Radial.Ambient Q}

include u in
theorem represents_product (F : Fin q → Radial.Ambient Q) (J : Finset (Fin q)) (a : Block)
    (hf : ∀ i, UniformMoment Q (fun _ => ⇑(F i))) :
    ∃ X, RepresentsProduct F J a X := by
  let f (ω : Field 2) := ∏ i ∈ J, F i ω
  obtain ⟨_,h⟩ := UniformMoment.product J (fun i _ => ⇑(F i)) (fun i _ => hf i) 4 (by decide)
  have hF : MemLp f 4 μ := by simpa only [Nat.cast_ofNat] using (h 0).1
  have hG : MemLp a.value 2 μ := Shear.Net.Law.memLp_product u.regular.products _
  have hs : MemLp (f * f) 2 μ := by
    have : ENNReal.HolderTriple 4 4 2 := by norm_cast; exact_mod_cast Reference.LocalTest.doubled 2
    exact hF.mul hF
  have hm : MemLp (fun ω => f ω * a.value ω) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      (hF.aestronglyMeasurable.mul hG.aestronglyMeasurable)).mpr ?_
    have h₂ : MemLp (a.join a).value 2 μ := Shear.Net.Law.memLp_product u.regular.products _
    refine (hs.integrable_mul h₂).congr (.of_forall fun ω => ?_)
    simp only [Pi.mul_apply,Block.value_join,pow_two]
    ring
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem RepresentsProduct.insert (hX : RepresentsProduct F J a X) {i : Fin q} (hi : i ∉ J) :
    withWord F (insert i J) a = ⟪F i,X⟫ := by
  rw [withWord,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX] with ω hω
  rw [Real.inner_apply,hω,prod_insert hi,mul_assoc]

theorem RepresentsProduct.join (hX : RepresentsProduct F J a X) (b : Block) :
    withWord F J (a.join b) = ⟪X,obs b⟫ := by
  rw [withWord,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX,Shear.Net.Law.product_ae u.regular.products b.tests] with ω hω hb
  rw [Real.inner_apply,raw,hω,hb,Block.value_join,← mul_assoc]
  rfl

theorem RepresentsProduct.record (hX : RepresentsProduct F J a X) {U : Set (Point 2)}
    (ha : Within U a) (hf : ∀ i ∈ J, AEStronglyMeasurable[info U] (F i) μ) :
    AEStronglyMeasurable[info U] X μ := by
  have h₁ : AEStronglyMeasurable[info U] (fun ω => ∏ i ∈ J, F i ω) μ := by
    clear hX
    induction J using Finset.induction_on with
    | empty => simp only [prod_empty]; exact aestronglyMeasurable_const
    | @insert i J hi ih =>
      simp only [prod_insert hi]
      exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))
  have h₂ : Measurable[info U] a.value := by
    let _ : MeasurableSpace (Field 2) := info U
    exact Finset.measurable_prod _ fun i _ => evaluate (component_compact (a.l i) (ha i).1)
      ((component_support _ _).trans (ha i).2)
  exact (h₁.mul h₂.stronglyMeasurable.aestronglyMeasurable).congr hX.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
