module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window
import Mathlib.Tactic.Linarith

/-! A single lattice site and one observation box work for all
magnetic exponents. The radial charge of the unscaled translated
probe stays bounded below by a strictly positive constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Stress.Insertion.Radial (Good axisTime radius_axisTime)
open Stress.Fusion.Odd
open Stress.Multiple.Expansion.Window (Valid)
open Letter.Packet.Field
open Letter.Packet.Field.Low.Window (density integral_pos mass)
open Letter.Packet.Field.Model (ball)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Recovery.Layer.Match
open scoped Topology RealInnerProductSpace Classical

variable {μ Q : FieldLaw 2} {Δ : ℝ} {ψ : RealTest} {N : ℕ} {i : Site}

theorem site (hp : Pack.Probe μ ψ) :
    ∃ N : ℕ, ∃ i ∈ box N, ∀ Δ : ℝ, Valid (fun _ : Fin 1 => density Δ ψ N i) := by
  let x : Config 2 1 := fun _ => (1/8 : ℝ) • axisTime
  have h₁ (j) : Critical.Interaction.radius (x j) < 1/4 := by
    unfold x
    rw [Stress.Geometry.interaction_radius,Stress.Geometry.radius_smul (by norm_num : (0:ℝ) ≤ 1/8),
      radius_axisTime]
    norm_num
  have hx : Good x := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_,fun i => (h₁ i).trans (by norm_num)⟩
    intro i h
    have he := congrFun h 0
    norm_num [x] at he
  obtain ⟨δ,hδ,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx.eventually
  obtain ⟨N,hN,hw⟩ := ((Low.Window.grid_box h₁).and (Low.Window.near hp 0 x hδ)).exists
  let i := Low.Window.grid N (x 0)
  refine ⟨N,i,hN 0,fun Δ => Low.Window.valid hδ (x := x) (fun _ hy => hu hy) _ ?_⟩
  have he : ⇑(density Δ ψ N i) = ⇑(density 0 ψ N i) :=
    funext fun y => by rw [Low.Window.density_apply,Low.Window.density_apply]
  intro j y hy
  rw [he] at hy
  exact hw j y hy

theorem charge (hp : Pack.Probe μ ψ)
    (hv : Valid (fun _ : Fin 1 => density Δ ψ N i))
    (s : Letter.Packet.Field.Radial.System Q Δ) (hΔ : Δ ≤ 1) :
    let X := Low.magnetic ψ (fun _ : Fin 1 => 0) (fun _ => i)
    ∃ (h : MemLp X 2 (normalizedLaw Q).toMeasure)
      (hi : h.toLp _ ∈ Letter.Packet.Field.Radial.interior Q 0 (ball N)),
      (∫ x, ψ x) / (ball N).val ≤
        ⟪Letter.Packet.Field.Radial.inward s 0 (ball N) ⟨_,hi⟩,
          Magnet.state (normalizedKernel Q) Δ 0⟫ := by
  intro X
  obtain ⟨h,hi,he⟩ := Low.Window.exact_reading s hp N (fun _ => i) (fun _ : Fin 1 => 0) hv
  refine ⟨h,hi,?_⟩
  have hu := one_window s.geometry hv
  rw [← he,pow_one,real_inner_smul_left,mass hp] at hu
  have hb : 1 ≤ (ball N).val := by
    change 1 ≤ 2*((N:ℝ)+1)
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hk : (ball N).val^Δ ≤ (ball N).val :=
    (Real.rpow_le_rpow_of_exponent_le hb hΔ).trans_eq (Real.rpow_one _)
  have hpos := integral_pos hp
  have h₀ := Real.rpow_pos_of_pos (ball N).property Δ
  rw [div_mul_eq_mul_div,(div_eq_iff hpos.ne'),one_mul] at hu
  exact (div_le_div_of_nonneg_left hpos.le h₀ hk).trans
    ((div_le_iff₀' h₀).mpr hu.ge)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
