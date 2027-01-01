module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Core
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular

/-! Each upper magnetic word belongs to the actual closed space of exterior readings. All components use the same scale and chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility

open Critical QFTInfra.Foundation Filter MeasureTheory
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial (Good state)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom Interior packet radial raw)
open Plane.Vertex (Joint unit chart)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {a : Test Q c} {n : ℕ}
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
variable (s : Radial.System Q Δ)


open Stress.Multiple.Expansion.Window (Valid window)
open Current.Lattice.Identify (Upward)

theorem test_word (h : Joint Q) (d : Scalar.Law Q c Δ) (hc : c ≠ 0)
    {f : Fin n → RealTest} (hf : Valid f) (hu : ∀ i, Upper (f i)) :
    window G₀ Δ (fun _ => 0) f ∈ Mode.core s c := by
  let b : Block := ⟨n,fun _ => 0,f⟩
  have hb : b.valid := hf
  let w : Atom := ⟨b,Stress.Shear.Net.Window.interior_of_valid hb⟩
  have hr : Plane.Vertex.atom Q Δ w = window G₀ Δ (fun _ => 0) f :=
    Stress.Shear.Net.Window.radial_eq s.geometry.conformal hb
  rw [← hr]
  refine Submodule.topologicalClosure_minimal (Mode.core s c) le_rfl (Mode.closed s c) ?_
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun z hz => ?_
  rw [real_inner_comm,← read s h z w,L2.inner_def]
  have hv := moment s (chart s h 0 unit z) hc
    (fun _ hg => vanish s d h z (fun _ ha => hz _ (Mode.single s ha)) hg) f hu
  refine Eq.trans (integral_congr_ae ?_) hv
  filter_upwards [Stress.Shear.Net.Law.product_ae s.regular.products w.val.tests] with ω hω
  rw [Real.inner_apply,show raw s.regular.products w.val ω = ∏ k, ω (w.val.tests k) from hω]
  exact mul_comm _ _

theorem upper_word (h : Joint Q) (d : Scalar.Law Q c Δ) (hc : c ≠ 0)
    {x : Config 2 n} (hx : Good x) (hu : Upward x) :
    state G₀ Δ (fun _ => 0) x ∈ Mode.core s c := by
  refine (Mode.closed s c).closure_subset_iff.mpr (Set.Subset.refl _) ?_
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨f,hf,hw,he⟩ := approach s hx hu hε
  exact ⟨_,test_word s h d hc hf hw,(dist_comm _ _).trans_lt he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
