module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite-width continuity, symmetry and trace in the common exterior. -/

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

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

open Planar.Stress (Tensor)


namespace Dual

variable {r ρ : ℝ} {a x : Point 2}
    (S : View hν F p s T W κ M δ R₀ r a Λ)

include S

theorem View.place_continuousAt {P : Table} (hρ : 0 < ρ)
    (h₁ : 10*(R₀+ρ) < ‖x‖) (h₂ : 10*(r+ρ) < dist x a)
    (hP : P ∈ Clean (ball 0 ρ)) : ContinuousAt (fun y => Λ (place y P)) x := by
  obtain ⟨K,_,hb⟩ := S.observer.bound (‖x‖+ρ) (by positivity)
  have hc : LocalBound hν F p Q Λ x ρ K := fun hZ => hb hρ hZ h₁ h₂ le_rfl
  have hl : Converges (𝓝 x) (fun y => place y P) (place x P)
      ((fun z => z + x) '' ball 0 ρ) := by
    refine (Converges.const (l := 𝓝 x) hP).push (f := fun y z => z + y) (u := fun _ _ => 1)
      (u₀ := fun _ => 1) (fun z₀ _ z hz => ⟨hz.add tendsto_id,tendsto_const_nhds⟩)
      (add_left_injective x).injOn
  refine hc.tendsto S.raw S.probe S.fixed S.cluster S.scales s S.dimension hρ hl ?_
  rintro _ ⟨w,hw,rfl⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
  exact mem_ball_zero_iff.mp hw

theorem View.tensor_continuousAt (hx : Free R₀ r a x) :
    ContinuousAt (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0) x := by
  obtain ⟨d,hd,hL⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_free R₀ r a).mem_nhds hx)
  have hc := isCompact_closedBall x d
  obtain ⟨ρ,hρ,hm⟩ := compact_margin hc (fun _ hy => hL hy)
  have hx' : x ∈ closedBall x d := mem_closedBall_self hd.le
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨e,he₁,hu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos hρ))).and
    (S.uniform hc (fun _ hy => hL hy) he)).exists
  have ht := S.place_continuousAt hρ (hm x hx').1 (hm x hx').2
    (scaled_ball S.templates i j he₁.1 (by linarith only [he₁.2]))
  filter_upwards [closedBall_mem_nhds x hd,Metric.tendsto_nhds.mp ht.tendsto _ he] with y hy ht'
  let F (z : Point 2) := Λ (place z (scaled Δ e (W i j)))
  let G (z : Point 2) := tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0 z i j
  change dist (G y) (G x) < ε
  have h₃ : dist (F y) (F x) < ε/4 := ht'
  have h₄ : dist (F y) (G y) ≤ ε/4 := hu y hy i j
  have h₅ : dist (F x) (G x) ≤ ε/4 := hu x hx' i j
  linarith only [h₃,h₄,h₅,dist_triangle (G y) (F y) (G x),dist_triangle (F y) (F x) (G x),
    dist_comm (G y) (F y),hε]

theorem View.zero_response {Y : Table} (hx : Free R₀ r a x) (hY : Y ∈ Clean (Inner 0 unit))
    (h₀ : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ Y) = 0) :
    Tendsto (fun e => Λ (place x (scaled Δ e Y))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,hR,B,_,hB⟩ := S.observer.at_point hx
  obtain ⟨C,b,hb,hC⟩ := S.base.zero_price hR hY h₀
  have ht := (((Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul C).const_mul B
  rw [Real.zero_rpow hb.ne',mul_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with e he
  have he' : 2*e < R := by linarith only [he.2]
  have hsmall := mul_le_of_le_one_right he.1.le (show unit ≤ 1 by unfold unit; norm_num)
  have hc := clean_mono (inner_unit_ball (show e*unit ≤ R by linarith only [hsmall,he.1,he'])) (clean_scaled
    (Δ := Δ) he.1 hY)
  rw [Real.norm_eq_abs]
  exact hB hc (hC e he.1 he')

theorem View.tensor_symmetric
    (hx : Free R₀ r a x) : (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0 x).IsSymm := by
  ext i j
  change tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0 x j i = tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0 x i j
  have hY := Submodule.sub_mem _ (template_clean S.templates j i) (template_clean S.templates i j)
  have hz := S.zero_response hx hY (by
    rw [map_sub,map_sub,S.templates.low,S.templates.low,S.stress.covariant.symmetric,sub_self])
  refine sub_eq_zero.mp (tendsto_nhds_unique ((S.entry_limit hx j i).sub (S.entry_limit hx i j)) ?_)
  simpa only [scaled,map_sub,smul_sub] using hz

theorem View.tensor_trace
    (hx : Free R₀ r a x) : (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0 x).trace = 0 := by
  have hY : ∑ i, W i i ∈ Clean (Inner 0 unit) := Submodule.sum_mem _ fun i _ => template_clean S.templates i i
  have hz := S.zero_response hx hY (by
    simp only [map_sum,S.templates.low]
    rw [← Submodule.coe_sum,S.stress.covariant.traceless]
    rfl)
  have ht := tendsto_finsetSum Finset.univ fun i _ => S.entry_limit hx i i
  refine tendsto_nhds_unique ht ?_
  simpa only [scaled,map_sum,Finset.smul_sum] using hz

end Dual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
