module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Embed

/-! Embed the entire family of infinite-volume time-zero spaces.
The rowwise limit is taken at its own temperature, so the order of
the three limits does not impose a common bound on the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Light.Plane (assemble atom atom_empty vector_of_row_error)
open Ultra

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

abbrev family (b : ℕ → Band) := fun i => Whole (b i)

def push : sections (family b) →ₗ[ℂ] sections Wave.Layer where
  toFun x := ⟨fun p => restrict (b p.1) p (x.val p.1),by
    obtain ⟨C,hC⟩ := x.property
    exact ⟨C,fun p => (((restrict (b p.1) p).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound (b p.1) p))).trans (hC p.1)⟩⟩
  map_add' x y := Subtype.ext (funext fun p => map_add (restrict (b p.1) p) (x.val p.1) (y.val p.1))
  map_smul' c x := Subtype.ext (funext fun p => map_smul (restrict (b p.1) p) c (x.val p.1))

theorem push_apply (x : sections (family b)) (p : Index) :
    (push b x).val p = restrict (b p.1) p (x.val p.1) := rfl

include hv in
theorem inner_push (x y : sections (family b)) :
    ⟪vector V (push b x),vector V (push b y)⟫_ℂ = ⟪vector U x,vector U y⟫_ℂ := by
  apply tendsto_nhds_unique (inner_vector V (push b x) (push b y))
  simp only [push_apply]
  refine (assemble (inner_vector U x y)
    (f := fun i p => ⟪restrict (b i) p (x.val i),restrict (b i) p (y.val i)⟫_ℂ) ?_).mono_left hv
  intro i
  have he := (tendsto_const_nhds (x := x.val i)).inner (𝕜 := ℂ)
    (return_limit (b i) (pure i) (y.val i))
  simpa only [ContinuousLinearMap.adjoint_inner_right] using he

include hv in
theorem norm_push (x : sections (family b)) : ‖vector V (push b x)‖ = ‖vector U x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_push b hv,← norm_eq_sqrt_re_inner]

def embed (hv : (V : Filter Index) ≤ mesh U) :
    Ultra.Space U (family b) →ₗᵢ[ℂ] Ultra.Space V Wave.Layer :=
  Ultra.embed U V (push b) (norm_push b hv)

theorem embed_vector (x : sections (family b)) :
    embed b hv (vector U x) = vector V (push b x) :=
  Ultra.embed_apply U V (push b) (norm_push b hv) x

def vacuum : sections (family b) :=
  ⟨fun i => unitVector (b i),1,fun _ => (UniqueCFT.Entropy.Planar.norm_vacuum _ _).le⟩

set_option maxHeartbeats 480000 in
theorem embed_vacuum :
    embed b hv (vector U (vacuum b)) = vector V (state b) := by
  rw [embed_vector]
  apply vector_of_row_error hv
  intro i
  let x : Row (∅ : Finset Bit) := fun _ => false
  have hx (j : ℕ) : (vacuum b).val j = atom (XY.freeState (b j)) x :=
    Subtype.ext (atom_empty _ x).symm
  refine (atom_limit (b i) (pure i) x).congr' ?_
  refine eventually_mesh.mpr (eventually_pure.mpr ?_)
  refine .of_forall fun n => .of_forall fun k => ?_
  dsimp only
  rw [push_apply,hx,sampleAtom_empty]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
