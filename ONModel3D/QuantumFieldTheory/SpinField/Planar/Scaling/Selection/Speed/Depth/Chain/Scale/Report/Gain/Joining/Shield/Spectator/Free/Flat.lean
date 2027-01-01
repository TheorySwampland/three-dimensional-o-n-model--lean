module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Moved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith

/-! Recover translations as limits of centered admissible motions. At every finite pole the original upper bound applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation QFTInfra.CFT Filter Matrix
open Critical Network NonGaussian
open Network.Mobius (Motion Ball face up face_center face_weight face_pole Far flip_orth)
open Stress (Tensor)
open Stress.Geometry (radius_sq)
open scoped Topology

variable {c x : Point 2} {ρ : ℝ}

open Network.Mobius.Table (Clean Converges act place Moved Priced)

def distance (n : ℕ) : ℝ := (n:ℝ)+1

theorem distance_pos (n : ℕ) : 0 < distance n := by
  unfold distance
  positivity

theorem distance_top : Tendsto distance atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

def motion (c : Point 2) (n : ℕ) : Motion := chart c (distance n) (distance_pos n)

theorem motion_field (c : Point 2) {x : ℕ → Point 2} {v : Point 2}
    (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => (motion c n).map (x n)) atTop (𝓝 (v + -c)) ∧
    Tendsto (fun n => (motion c n).weight (x n)) atTop (𝓝 1) := by
  have hh := hx.sub_const c
  have hu := (Stress.Geometry.continuous_radius.tendsto (v-c)).comp hh
  have ht : Tendsto (fun n => (distance n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp distance_top
  have hf : Tendsto (fun n => factor (distance n)⁻¹ (x n - c)) atTop (𝓝 1) := by
    have hh₂ := tendsto_pi_nhds.mp hh 2
    have h := (((hu.pow 2).mul (ht.pow 2)).sub ((ht.const_mul 2).mul hh₂)).add_const 1
    simpa only [Function.comp_apply,Pi.sub_apply,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
      zero_mul,sub_zero,zero_add,factor] using h
  have hw : Tendsto (fun n => (motion c n).weight (x n)) atTop (𝓝 1) := by
    have h := hf.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun n => (chart_weight (distance_pos n) c (x n)).symm
  refine ⟨?_,hw⟩
  have h := hw.smul (hh.sub ((ht.mul (hu.pow 2)).smul_const up))
  rw [zero_mul,zero_smul,sub_zero,one_smul,sub_eq_add_neg] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually_lt_const (lt_add_one _),
    distance_top.eventually_ge_atTop (QFTInfra.Foundation.radius (v-c)+1)] with n hn ht'
  replace hn := hn.trans_le ht'
  refine (chart_map (distance_pos n) ?_).symm
  intro he
  change QFTInfra.Foundation.radius (x n - c) < _ at hn
  rw [he,(chart_center c (distance_pos n)).2.2] at hn
  exact hn.false

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {T : Mobius.Table} {r M Δ : ℝ}

theorem flat (hr : 0 < r) (hc : T ∈ Clean (Ball c r))
    (hm : Moved hν S p Q Δ T c r M) :
    ∃ T' : ℕ → Mobius.Table,
      Converges atTop T' (place (-c) T) (Metric.ball 0 (2*r)) ∧
      ∀ᶠ n in atTop, Priced hν S p Q (T' n) (2*r) M := by
  refine ⟨fun n => act Δ (motion c n) T,?_,?_⟩
  · refine ((Converges.const (l := (atTop : Filter ℕ)) hc).push
      (f := fun n => (motion c n).map) (u := fun n x => (motion c n).weight x ^ Δ)
      (u₀ := fun _ => 1) ?_ (add_left_injective (-c)).injOn).mono ?_
    · intro v _ x hx
      obtain ⟨h₁,h₂⟩ := motion_field c hx
      refine ⟨h₁,?_⟩
      simpa only [Real.one_rpow] using h₂.rpow_const (p := Δ) (Or.inl one_ne_zero)
    rintro _ ⟨x,hx,rfl⟩
    change QFTInfra.Foundation.radius (x-c) < r at hx
    rw [mem_ball_zero_iff]
    change ‖x + -c‖ < 2*r
    rw [← sub_eq_add_neg]
    exact (Current.Multiple.norm_le_radius _).trans_lt (hx.trans (by linarith only [hr]))
  filter_upwards [distance_top.eventually_ge_atTop (1024*r)] with n hn
  obtain ⟨h₀,h₁,h₂⟩ := chart_center c (distance_pos n)
  have hp := hm (motion c n) h₀ ⟨hr,by norm_num,hn.trans_eq h₂.symm⟩
  rw [motion,h₁,one_mul] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
