module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Monomial
import Mathlib.Tactic.Linarith

/-! Continuity of the radial state of a pair of separate tables under
translations of each table. -/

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

open Planar.Stress.Insertion.Radial (state_smooth good_open)

variable {Q : FieldLaw 2} {Δ : ℝ} {I : Type*} {l : Filter I}

/-- A convergent family away from the origin and the unit sphere. -/
theorem state_tendsto (s : System Q Δ) {Z : I → Table} {Y : Table} (h : Converges l Z Y (Inner 0 1)) :
    Tendsto (fun q => Table.state (normalizedKernel Q) Δ (Z q)) l (𝓝 (Table.state (normalizedKernel Q) Δ Y)) := by
  obtain ⟨J,_,n,i,c,c₀,x,x₀,hZ,hY,hc,hx,hi,hV⟩ := h
  simp only [hZ,hY,map_sum,map_smul]
  refine tendsto_finsetSum _ fun j _ => (hc j).smul ?_
  have hg : Good (x₀ j) := by
    refine ⟨hi j,fun k => (hV j k).1,fun k => ?_⟩
    have := (hV j k).2
    rwa [sub_zero] at this
  rw [state_monic s _ hg]
  refine ((state_smooth s.geometry.conformal (i j) hg).continuousAt.tendsto.comp (hx j)).congr' ?_
  filter_upwards [(hx j).eventually ((good_open _).eventually_mem hg)] with q hq
  exact (state_monic s _ hq).symm

/-- Translation of a small table along a convergent family of centres. -/
theorem converges_place {Y : Table} {v : Point 2} {u : I → Point 2} {r : ℝ}
    (hY : Y ∈ Clean (ball 0 r)) (hu : Tendsto u l (𝓝 v)) :
    Converges l (fun q => place (u q) Y) (place v Y) (ball v r) := by
  refine ((Converges.const (l := l) hY).push (f := fun q x => x + u q) (f₀ := fun x => x + v)
    (u := fun _ _ => 1) (u₀ := fun _ => 1) (fun x₀ _ x hx => ⟨hx.add hu,tendsto_const_nhds⟩)
    (add_left_injective v).injOn).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
  exact mem_ball_zero_iff.mp hx

theorem converges_pair {Y Z : Table} (hY : Y ∈ Clean (ball 0 small)) (hZ : Z ∈ Clean (ball 0 small))
    {y v : Point 2} (hy : y ∈ shell) (hv : v ∈ closedBall base reach)
    {u w : I → Point 2} (hu : Tendsto u l (𝓝 y)) (hw : Tendsto w l (𝓝 v)) :
    Converges l (fun q => place (u q) Y * place (w q) Z) (place y Y * place v Z) (Inner 0 1) := by
  have ha := shell_apart hy (mem_closedBall.mp hv)
  have hs := small_pos
  exact ((converges_place hY hu).mul (converges_place hZ hw) (ball_disjoint_ball
    (by linarith only [ha,hs]))).mono (Set.union_subset (frame_inner (mem_closedBall.mp hy.1))
      (frame_inner (reach_near (mem_closedBall.mp hv))))

theorem state_pair_continuous (s : System Q Δ) {Y Z : Table} (hY : Y ∈ Clean (ball 0 small))
    (hZ : Z ∈ Clean (ball 0 small)) :
    ContinuousOn (fun q : Point 2 × Point 2 => Table.state (normalizedKernel Q) Δ
      (place q.1 Y * place q.2 Z)) (shell ×ˢ closedBall base reach) := by
  intro q hq
  exact (show ContinuousAt _ q from state_tendsto s (converges_pair hY hZ hq.1 hq.2
    continuous_fst.continuousAt.tendsto continuous_snd.continuousAt.tendsto)).continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
