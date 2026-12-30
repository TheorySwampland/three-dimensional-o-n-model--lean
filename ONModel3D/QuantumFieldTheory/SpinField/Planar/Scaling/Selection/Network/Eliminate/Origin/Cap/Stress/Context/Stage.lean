module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Focus
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two small scales. The inner limit takes the width of the shell
stress to zero with the width of the moving mark fixed. For the scalar
reading the two widths can tend to zero together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

variable {n : ℕ} {R₀ R d B : ℝ} {x : Point 2} {z : Config 2 n}
    {v : ℝ → Point 2} {c : Panel → Fin 3 → Fin 3 → ℝ}

/-- Outer scale first, shell scale second. -/
def nested : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ))

instance nested_neBot : nested.NeBot := by
  refine forall_mem_nonempty_iff_neBot.mp ?_
  intro A h
  obtain ⟨a,ha⟩ := (mem_curry_iff.mp h).exists
  obtain ⟨e,he⟩ := ha.exists
  exact ⟨(a,e),he⟩

theorem nested_fst : Tendsto Prod.fst nested (𝓝[>] (0:ℝ)) := tendsto_fst.mono_left curry_le_prod

theorem nested_snd : Tendsto Prod.snd nested (𝓝[>] (0:ℝ)) := tendsto_snd.mono_left curry_le_prod

theorem fine_cons {I : Type*} {l : Filter I} {a : I → ℝ} {e : I → Fin n → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (he : Tendsto e l (fine n)) :
    Tendsto (fun r => (Fin.cons (a r) (e r) : Fin (n+1) → ℝ)) l (fine (n+1)) := by
  refine tendsto_pi.mpr fun k => ?_
  cases k using Fin.cases with
  | zero => exact ha
  | succ i => exact (tendsto_pi.mp he i)

theorem scale_fine (hd : 0 < d) : Tendsto (fun a => d*a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have := (tendsto_id.const_mul d : Tendsto (fun r : ℝ => d*r) (𝓝 0) _).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [mul_zero] at this
  · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hd hr

def stamp (n : ℕ) (d : ℝ) (r : ℝ × ℝ) : Fin (n+1+1) → ℝ :=
  Fin.cons (d*r.2) (Fin.cons (d*r.1) fun _ => r.1)

theorem stamp_fine (n : ℕ) (hd : 0 < d) : Tendsto (stamp n d) nested (fine (n+1+1)) :=
  fine_cons ((scale_fine hd).comp nested_snd)
    (fine_cons ((scale_fine hd).comp nested_fst) (fine_diagonal.comp nested_fst))

/-- First the shell field, then the moving mark, then the fixed marks. -/
def stage (x : Point 2) (z : Config 2 n) (d : ℝ) (v : ℝ → Point 2) (q : Panel) : Config 2 (n+1+1) :=
  Fin.cons (frameMap x d q.2) (Fin.cons (frameMap x d (v q.1)) z)

def tagPair (μ : Mark) (η : Fin n → Mark) (i j : Fin 3) : Fin (n+1+1) → Mark :=
  Fin.cons (.inr (i,j)) (Fin.cons μ η)

theorem stage_continuous (x : Point 2) (z : Config 2 n) (d : ℝ) (hv : Continuous v) :
    Continuous (stage x z d v) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero =>
    change Continuous fun q : Panel => frameMap x d q.2
    unfold frameMap
    fun_prop
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change Continuous fun q : Panel => frameMap x d (v q.1)
      unfold frameMap
      fun_prop
    | succ i => exact continuous_const

theorem Clearing.free_stage (h : Clearing R₀ x z R) (hd : 0 < d) (hd' : 2*d < R) (hv : Guided v c B)
    (q : Panel) (hq : q ∈ panel) : Free₀ R₀ (stage x z d v q) := by
  have h₁ := hv.near _ hq.1
  refine h.free_pair (frameMap_close _ hd hd' (mem_closedBall.mp hq.2.1))
    (frameMap_close _ hd hd' (reach_near h₁)) ?_
  intro he
  have he' : q.2 = v q.1 := frameMap_injective x hd he
  have ha := shell_apart hq.2 h₁
  rw [he',dist_self] at ha
  linarith only [ha,small_pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
