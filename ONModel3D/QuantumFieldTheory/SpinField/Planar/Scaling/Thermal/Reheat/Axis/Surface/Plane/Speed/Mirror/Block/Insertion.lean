module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Markov

/-! A digit matrix unit inserts a two-layer reading. Cylinder density
and the reflected norm bound extend the insertion to all bounded tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Set
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Row pair area hit measurable_hit observed_hit continuous_pair entry decompose)
open Recovery.Plane.Sheet.Mirror (reflection reflection_read Gate gate alignedRows hit_union)
open Recovery.Plane.Sheet.Mirror.Time (Bounded readLp readLp_ae project bounded_memLp)
open Recovery.Plane.Sheet.Mirror.Block (Reading vector vector_ae measurable_read bound_read
  compress compress_ae read_memLp mask mask_bound norm_mask mirror_hit reflect_twice
  change_read seed seed_refine compress_seed)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

variable {s t : Finset Bit}

open Light.Plane (atom atom_dense)
open scoped Classical

variable {x y : Row s} (B : Gate x y) {T : Whole β →L[ℂ] Whole β}

/-- The pairing on finite cylinders determines the transformation on
all bounded future readings, by the reflected norm estimate. -/
theorem push_project (hT : Realizes β x y T)
    (V : Reading) : T (compress ρ V) = compress ρ (push β B V) := by
  let seeds : Set (Whole β) := {v | ∃ (r : Finset Bit) (a : Row r), atom ρ a = v}
  let K : Submodule ℂ Reading :=
    LinearMap.ker (T.toLinearMap.comp (compress ρ) - (compress ρ).comp (push β B))
  have hs : Submodule.span ℂ seeds ≤ K.map (compress ρ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,a,rfl⟩
    refine ⟨seed a,LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_),compress_seed ρ a⟩
    change T (compress ρ (seed a)) = compress ρ (push β B (seed a))
    rw [compress_seed,push_atom β B hT]
  have hd : compress ρ V ∈ closure (Submodule.span ℂ seeds : Set (Whole β)) := by
    change compress ρ V ∈ (Submodule.span ℂ seeds).topologicalClosure
    rw [show (Submodule.span ℂ seeds).topologicalClosure = ⊤ from atom_dense ρ]
    exact Submodule.mem_top
  let E := {z : Whole β | ‖T z - compress ρ (push β B V)‖ ≤ ‖z - compress ρ V‖}
  have he : IsClosed E := isClosed_le
    ((T.continuous.sub continuous_const).norm) ((continuous_id.sub continuous_const).norm)
  have hsub : (Submodule.span ℂ seeds : Set (Whole β)) ⊆ E := by
    intro z hz
    obtain ⟨W,hW,rfl⟩ := hs hz
    have hw : T (compress ρ W) = compress ρ (push β B W) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp hW)
    change ‖T (compress ρ W) - compress ρ (push β B V)‖ ≤ ‖compress ρ W - compress ρ V‖
    rw [hw,← map_sub,← map_sub,← map_sub]
    exact norm_push β B (W - V)
  have h := closure_minimal hsub he hd
  change ‖T (compress ρ V) - compress ρ (push β B V)‖ ≤ ‖compress ρ V - compress ρ V‖ at h
  rw [sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (h.antisymm (norm_nonneg _)))

theorem test_reading (U : Config → ℂ)
    (hU : Measurable[observed 2 (lower 0 0)] U) (bU : Bounded U) (V : Reading) :
    (∫ σ, star (U σ) * V.val σ ∂μ) =
      ⟪project (readLp ρ U hU bU),compress ρ V⟫ := by
  let u := readLp ρ U hU bU
  let v := readLp ρ V.val (measurable_read V) (bound_read V)
  have hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨U,hU.stronglyMeasurable,readLp_ae ρ U hU bU⟩
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨V.val,(measurable_read V).stronglyMeasurable,vector_ae ρ V⟩
  rw [← Recovery.Plane.Sheet.Mirror.Time.readLp_inner ρ U V.val hU (measurable_read V) bU (bound_read V)]
  change ⟪u,v⟫ = ⟪project u,project v⟫
  rw [Time.cross_inner β hu hv]
  unfold project
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- Realize a matrix unit by a two-layer spin reading. A test strictly
above the action is unchanged by the layer-zero rotations. -/
theorem inserts (hT : Realizes β x y T) :
    Time.Inserts β (value β B) T := by
  intro U V hU hV bU bV
  let W : Reading := ⟨V,Recovery.Plane.Sheet.Mirror.Time.future_at_zero hV,bV⟩
  have hv (σ : Config) : V (B.change σ) = V σ := by
    apply dependsOn_of_observed hV
    intro i hi
    change 1 ≤ i 0 at hi
    exact B.change_off σ (by omega)
  change _ = ⟪project (readLp ρ U hU bU),T (compress ρ W)⟫
  rw [push_project β B hT,← test_reading β U hU bU]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change star (U σ) * value β B σ * V σ = star (U σ) * (value β B σ * V (B.change σ))
  rw [hv,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block
end
