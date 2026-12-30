module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strong

/-! Align the inner cylinder vectors on one temperature row, retaining
the actual finite vacuum on the unused digits. The round trip converges
strongly to the identity before the physical scale limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Row)
open Light.Plane (atom align align_bound align_event atom_orthogonal atom_refine norm_atom
  atom_dense strong_of_total)

variable (β : Band) (p : Index)

def restrict : Whole β →L[ℂ] Wave.Layer p :=
  align (fun z : Row (selected β p) => atom (XY.freeState β) z) (fun z => sampleAtom β p z)

theorem restrict_bound : ‖restrict β p‖ ≤ 1 :=
  align_bound (fun _ _ h => atom_orthogonal (XY.freeState β) h)
    (fun _ _ h => sampleAtom_orthogonal β p (selected_subset β p) h)

theorem restrict_adjoint : (restrict β p).adjoint =
    align (fun z : Row (selected β p) => sampleAtom β p z) (fun z => atom (XY.freeState β) z) := by
  rw [restrict,align,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem back_bound : ‖(restrict β p).adjoint‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact restrict_bound β p

theorem cost_norm :
    (∑ z : Row (selected β p), |‖atom (XY.freeState β) z‖-‖sampleAtom β p z‖|) ≤
      1 / ((depth β p:ℝ)+1) := by
  have h (z : Row (selected β p)) : ‖sampleAtom β p z‖ =
      Real.sqrt (UniqueCFT.Entropy.weight (data (sample β p.2.1)) z) := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),sampleAtom_self β p (selected_subset β p),
      RCLike.re_eq_complex_re,Complex.ofReal_re]
  simp only [norm_atom,h]
  exact (depth_spec β p).2

variable {β p} {s : Finset Bit}
open scoped Classical

set_option maxHeartbeats 480000 in
theorem atom_error (hs : s ⊆ selected β p) (x : Row s) :
    ‖restrict β p (atom (XY.freeState β) x) - sampleAtom β p x‖ ≤ 1 / ((depth β p:ℝ)+1) := by
  have he := align_event (H := Whole β) (E := Wave.Layer p) (J := Row (selected β p))
    (u := fun z => atom (XY.freeState β) z) (fun z => sampleAtom β p z)
    (fun _ _ h => atom_orthogonal _ h) (fun z => Wave.restrictBits hs z = x)
  have h := he.trans (cost_norm β p)
  rw [← atom_refine _ hs x,← sampleAtom_refine β p hs (selected_subset β p) x] at h
  exact h

theorem atom_back (hs : s ⊆ selected β p) (x : Row s) :
    ‖(restrict β p).adjoint (sampleAtom β p x) - atom (XY.freeState β) x‖ ≤
      1 / ((depth β p:ℝ)+1) := by
  rw [restrict_adjoint,atom_refine _ hs x,sampleAtom_refine β p hs (selected_subset β p) x]
  refine (align_event (fun z : Row (selected β p) => atom (XY.freeState β) z)
    (u := fun z => sampleAtom β p z)
    (fun _ _ h => sampleAtom_orthogonal β p (selected_subset β p) h)
    (fun z => Wave.restrictBits hs z = x)).trans ?_
  refine le_trans (le_of_eq ?_) (cost_norm β p)
  exact Finset.sum_congr rfl fun z _ => abs_sub_comm _ _

variable (β) (l : Filter ℕ)

theorem atom_limit (x : Row s) :
    Tendsto (fun p => ‖restrict β p (atom (XY.freeState β) x) - sampleAtom β p x‖) (mesh l) (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (((selected_limit β l).eventually (eventually_ge_atTop s)).mono fun _ hs =>
      atom_error hs x) (allowance_limit β l)

set_option maxHeartbeats 480000 in
theorem return_limit (x : Whole β) :
    Tendsto (fun p => (restrict β p).adjoint (restrict β p x)) (mesh l) (𝓝 x) := by
  apply strong_of_total (atom_dense (XY.freeState β))
    (fun p => (restrict β p).adjoint.comp (restrict β p)) _ _ x
  · intro p
    refine ((restrict β p).adjoint.opNorm_comp_le _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (back_bound β p)).trans (restrict_bound β p)
  rintro _ ⟨s,z,rfl⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := (allowance_limit β l).add (allowance_limit β l)
  rw [add_zero] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [(selected_limit β l).eventually (eventually_ge_atTop s)] with p hs
  rw [ContinuousLinearMap.comp_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((restrict β p).adjoint (sampleAtom β p z)) _).trans (add_le_add ?_ (atom_back hs z))
  rw [← map_sub]
  exact (((restrict β p).adjoint.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (back_bound _ _))).trans (atom_error hs z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
