module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Entry

/-! A matrix unit sends each cylinder indicator to the compressed
reading obtained by its Gibbs gate. -/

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

open Light.Plane (atom atom_ae atom_dense atom_refine)
open Light.Wave (restrictBits)
open Light.Edge.Coarse (act)
open scoped Classical Matrix.Norms.L2Operator

variable {x y : Row s} (B : Gate x y)

theorem seed_product (hd : Disjoint s t) (a b : Row (s ∪ t)) (σ : Config) :
    star ((seed a).val σ) * (push β B (seed b)).val σ =
      if alignedRows x y a b then
        (hit a).indicator (fun ω => ((factor β B) (reflection 0 0 ω) : ℂ)) σ else 0 := by
  change star ((hit a).indicator (fun _ => (1:ℂ)) σ) *
    ((hit x).indicator (fun ω => ((factor β B) (reflection 0 0 ω) : ℂ)) σ *
     (hit b).indicator (fun _ => (1:ℂ)) (B.change σ)) = _
  by_cases ha : σ ∈ hit a
  · rw [indicator_of_mem ha,star_one,one_mul]
    by_cases hx : σ ∈ hit x
    · rw [indicator_of_mem hx]
      by_cases hb : B.change σ ∈ hit b
      · rw [indicator_of_mem hb,mul_one,ite_eq_left (B.identifies hd ha hx hb),
          indicator_of_mem ha]
      rw [indicator_of_notMem hb,mul_zero,ite_eq_right (fun h => hb ((B.carries hd h σ).mpr ha))]
    rw [indicator_of_notMem hx,zero_mul,ite_eq_right (fun h : alignedRows x y a b =>
      hx (h.1 ▸ ((hit_union a σ).mp ha).1))]
  rw [indicator_of_notMem ha,star_zero,zero_mul]
  split
  · exact (indicator_of_notMem ha _).symm
  rfl

theorem factor_integral {u : Finset Bit} (a : Row u) :
    (∫ σ, (hit a).indicator (fun ω => ((factor β B) (reflection 0 0 ω) : ℂ)) σ ∂μ) =
      ((∫ σ in hit a, (factor β B) σ ∂μ : ℝ) : ℂ) := by
  let F := (hit a).indicator (fun ω => ((factor β B) ω : ℂ))
  have hf : Measurable F := (Complex.continuous_ofReal.measurable.comp
    (continuous_factor β B).measurable).indicator (measurable_hit a)
  have he := integral_map («μ» := μ) (reflection_preserving β 0 0).measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [(reflection_preserving β 0 0).map_eq] at he
  rw [← integral_complex_ofReal,← integral_indicator (measurable_hit a)]
  change _ = ∫ σ, F σ ∂μ
  rw [he]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [F]
  by_cases ha : σ ∈ hit a
  · rw [indicator_of_mem ha,indicator_of_mem ((mirror_hit _ _).mpr ha)]
  rw [indicator_of_notMem ha,indicator_of_notMem (mt (mirror_hit _ _).mp ha)]

variable {T : Whole β →L[ℂ] Whole β}

def Realizes (x y : Row s) (T : Whole β →L[ℂ] Whole β) : Prop :=
  ∀ (l : Filter ℕ) (v : Whole β),
    Tendsto (fun p => ‖act s (Matrix.single x y 1) p (restrict β p v) -
      restrict β p (T v)‖) (Light.mesh l) (𝓝 0)

set_option maxHeartbeats 850000 in
theorem seed_entry
    (hT : Realizes β x y T) (hd : Disjoint s t) (a b : Row (s ∪ t)) :
    ⟪atom ρ a,T (atom ρ b)⟫ = ⟪atom ρ a,compress ρ (push β B (seed b))⟫ := by
  classical
  unfold Realizes at hT
  refine (Cone.Position.single_entry β hd x y a b T hT).trans ?_
  change _ = ⟪atom ρ a,project (vector ρ (push β B (seed b)))⟫
  rw [Recovery.Plane.Sheet.Mirror.Time.project_inner,L2.inner_def]
  have he : (∫ σ, ⟪(atom ρ a).val σ,vector ρ (push β B (seed b)) σ⟫ ∂μ) =
      ∫ σ, star ((seed a).val σ) * (push β B (seed b)).val σ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [atom_ae ρ a,vector_ae ρ (push β B (seed b))] with σ ha hb
    rw [ha,hb,RCLike.inner_apply',starRingEnd_apply]
    rfl
  rw [he]
  split
  · rename_i h
    have hh : alignedRows x y a b := h
    rw [local_entry β B hd hh,← factor_integral β B a]
    exact integral_congr_ae (.of_forall fun σ =>
      ((seed_product β B hd a b σ).trans (ite_eq_left hh)).symm)
  rename_i h
  have hh : ¬ alignedRows x y a b := h
  exact (integral_zero Config ℂ).symm.trans (integral_congr_ae (.of_forall fun σ =>
    ((seed_product β B hd a b σ).trans (ite_eq_right hh)).symm))

theorem atom_entry
    (hT : Realizes β x y T) {u : Finset Bit} (a : Row t) (b : Row u) :
    ⟪atom ρ a,T (atom ρ b)⟫ = ⟪atom ρ a,compress ρ (push β B (seed b))⟫ := by
  let r := (t ∪ u) \ s
  have hs : Disjoint s r := disjoint_sdiff_self_right
  have hu : t ∪ u ⊆ s ∪ r := by
    intro i hi
    by_cases h : i ∈ s
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have ha : t ⊆ s ∪ r := Finset.subset_union_left.trans hu
  have hb : u ⊆ s ∪ r := Finset.subset_union_right.trans hu
  rw [atom_refine ρ ha a,sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : restrictBits ha c = a
  · rw [ite_eq_left hc,atom_refine ρ hb b,seed_refine hb b,map_sum,map_sum,map_sum,
      inner_sum,inner_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : restrictBits hb d = b
    · rw [ite_eq_left hd,ite_eq_left hd]
      exact seed_entry β B hT hs c d
    rw [ite_eq_right hd,ite_eq_right hd,map_zero,map_zero,map_zero]
  rw [ite_eq_right hc,inner_zero_left,inner_zero_left]

theorem push_atom (hT : Realizes β x y T) (b : Row t) :
    T (atom ρ b) = compress ρ (push β B (seed b)) := by
  let d := T (atom ρ b) - compress ρ (push β B (seed b))
  let K := ℂ ∙ d
  let seeds : Set (Whole β) := {v | ∃ (r : Finset Bit) (a : Row r), atom ρ a = v}
  have hs : Submodule.span ℂ seeds ≤ Kᗮ := Submodule.span_le.mpr (by
    rintro _ ⟨r,a,rfl⟩
    change atom ρ a ∈ (ℂ ∙ d)ᗮ
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    unfold d
    rw [inner_sub_right,atom_entry β B hT a b,sub_self])
  have ht := Submodule.topologicalClosure_minimal _ hs (Submodule.isClosed_orthogonal K)
  rw [show (Submodule.span ℂ seeds).topologicalClosure = ⊤ from atom_dense ρ] at ht
  have hz : d ∈ Kᗮ := ht Submodule.mem_top
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block
end
