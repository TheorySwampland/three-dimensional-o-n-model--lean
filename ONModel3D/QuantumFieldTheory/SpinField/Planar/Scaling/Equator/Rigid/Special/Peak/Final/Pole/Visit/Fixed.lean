module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Limit
import Mathlib.Tactic.Linarith

/-! The moving readout has the fixed-curvature limit of the initial magnetic chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

open Peak (Sample)

variable {r : Rates} {k N : ℕ} {γ C K L R x y t : ℝ} {j : ℕ}


theorem Budget.fixed (h : Budget r k γ) (ha : Spot.Tracking hν C k N) :
    s.Fixed (fun L R j => value s r L R j 0) := by
  intro T L R P hP hL hO hl hr hY a ha₀
  have ht : Tendsto (fun i => (T i:ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop ((hl.eventually_ge_atTop 0).mono fun _ h' => sub_nonneg.mp h') hL
  let x := fun i => γ*s.depth (L i) (R i) (T i)
  have hx : Tendsto x atTop atTop :=
    (Peak.Curvature.tendsto_scale s.initial.A.power ht hl hr).const_mul_atTop h.positive
  have hm := limit (s := s) hP hL hO hl hr hY ha₀ k hx
  have he : Tendsto (fun i => C * exp (-(4*x i))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using ((tendsto_exp_neg_atTop_nhds_zero.comp
      (hx.const_mul_atTop (show 0 < (4:ℝ) by norm_num))).const_mul C)
  have h₂ := hx.const_mul_atTop (show 0 < (2:ℝ) by norm_num)
  have h₀ : Tendsto (fun i => exp (-(2*x i))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp h₂
  have h₁ : Tendsto (fun i => exp (2*x i)) atTop atTop := tendsto_exp_atTop.comp h₂
  have hu : Tendsto (fun i => value s r (L i) (R i) (T i) 0 a -
      model hν k (x i) (T i) a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hL.eventually_ge_atTop 0,hx.eventually_ge_atTop 2,
      (width_grows ht).eventually_ge_atTop N,h₀.eventually (gt_mem_nhds ha₀),
      h₁.eventually_ge_atTop a] with i hi hj hn hp₀ hp₁
    rw [Real.norm_eq_abs]
    exact h.at_zero (s := s) (R := R i) (j := T i) ha hi hj
      (show x i ≤ 2*x i by linarith only [hj]) hn a ⟨hp₀.le,hp₁⟩
  have hd := hu.add hm
  rw [zero_add] at hd
  exact hd.congr fun _ => sub_add_cancel ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit
end
