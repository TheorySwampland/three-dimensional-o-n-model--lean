module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purity

/-! A bounded square operator applied to the vacuum can be evolved
at the exact lattice time of an earlier purification. The only
physical input concerns contractions at fixed physical parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)
open Positive.Cross.Plane (State embed heat)
open Positive.Disk (extension origin project0)
open Positive.Disk.Split (Outside)
open Positive.Square (Map)
open MeasureTheory StatisticalMechanics PhaseDiagram
open Wall (Observable vacuum)
open Positive.Cross (wave)
open Stiffness.Markov (reindex)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Selection.Threshold (Fiber)
open Positive.Cross (Space Frame)
open Positive.Cross.Plane (stable)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {C : Frame P l}
    {N p r : ι → ℕ} {a b t U B : ℝ} {J : ℕ}

def side (a : ℝ) (n : ℕ) : ℕ := max 1 (Positive.size a n)

theorem side_pos (a : ℝ) (n : ℕ) : 1 ≤ side a n := le_max_left ..

def column (a : ℝ) (n : ℕ) (T : Map (side a n)) : State :=
  (extension (side_pos a n)).act T origin

theorem norm_column (a : ℝ) (n : ℕ) (T : Map (side a n)) :
    ‖column a n T‖ ≤ ‖T‖ := by
  refine (((extension (side_pos a n)).act T).le_of_opNorm_le
    ((extension (side_pos a n)).norm T) origin).trans_eq ?_
  rw [Positive.Disk.origin_norm,mul_one]

/-- Only uniformly bounded vacuum columns are required, at one
fixed physical square and one fixed strictly positive time per test. -/
def Smoothing (C : Frame P l) (N : ι → ℕ) : Prop :=
  ∀ a > (0:ℝ), ∀ t > (0:ℝ), ∀ T : ∀ i, Map (side a (N i)),
    (∀ i, ‖T i‖ ≤ 1) →
    Approximable C (fun i => embed (Positive.Cross.Plane.evolve ⌊t*N i⌋₊ (column a (N i) (T i))))

theorem near {x y : ι → Space} (hx : Approximable C x)
    (hy : Tendsto (fun i => dist (y i) (x i)) l (𝓝 0)) : Approximable C y := by
  intro ε he
  have hf := half_pos he
  obtain ⟨w,hw⟩ := hx _ hf
  refine ⟨w,?_⟩
  filter_upwards [hw,hy.eventually_le_const hf] with i hi hj
  exact (dist_triangle _ _ _).trans ((add_le_add hj hi).trans_eq (add_halves ε))

theorem scaled {x : ι → Space} (hx : Approximable C x) (hB : 0 < B) :
    Approximable C (fun i => B • x i) := by
  intro ε hε
  obtain ⟨z,hz⟩ := hx (ε/B) (by positivity)
  refine ⟨B • z,?_⟩
  filter_upwards [hz] with i hi
  rw [map_smul,dist_smul₀,Real.norm_of_nonneg hB.le,mul_comm]
  exact (le_div_iff₀ hB).mp hi

theorem Smoothing.later (h : Smoothing C N) (hn : Tendsto N l atTop)
    (ha : 0 < a) (ht : 0 < t) (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t))
    (T : ∀ i, Map (side a (N i))) (hB : 0 < B) (hT : ∀ i, ‖T i‖ ≤ B) :
    Approximable C (fun i => embed (Positive.Cross.Plane.evolve (p i) (column a (N i) (T i)))) := by
  have hs := h _ ha _ ht (fun i => B⁻¹ • T i) fun i => by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ B⁻¹),inv_mul_le_iff₀ hB,mul_one]
    exact hT i
  have hu := scaled hs hB
  have hq : Tendsto (fun i => (⌊t*N i⌋₊:ℝ)/N i) l (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  have hv := stable (x := fun i => column a (N i) (T i)) hn ht hp
    (v := fun i => ⌊t*N i⌋₊) hq (.of_forall fun i => (norm_column ..).trans (hT i))
  refine near hu (hv.congr fun i => ?_)
  simp only [column,scale_act,smul_apply,Positive.Cross.Plane.evolve,map_smul,smul_smul,
    mul_inv_cancel₀ hB.ne',one_smul,embed.isometry.dist_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
