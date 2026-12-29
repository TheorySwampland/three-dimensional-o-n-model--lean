module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Source

/-! A real letter table approximating the single translated
magnetic probe keeps a nonzero magnetic projection. -/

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
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Depth.Radial.Magnetic.Spin (Source)
open Recovery.Letter

variable {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] {m : ℕ}
    {c : Spacing} {e : Tag.Gain} {M b freq τ : ℝ}

theorem overlap (v : Source Q Δ m A) (hp : Pack.Probe μ ψ) (hΔ : Δ ≤ 1)
    (hv : Valid (fun _ : Fin 1 => density Δ ψ N i))
    (f : (↥(box N) → A) → ℝ)
    (hf : lpNorm (mean v.W N f - Low.magnetic ψ (fun _ : Fin 1 => 0) (fun _ => i)) 2
      (normalizedLaw Q).toMeasure < (∫ x, ψ x) / (ball N).val) :
    ⟪(v.cylinder f).read v.system, Magnet.state (normalizedKernel Q) Δ 0⟫ ≠ 0 := by
  obtain ⟨h,hi,hu⟩ := charge hp hv v.system hΔ
  let P := (v.cylinder f).vector v.system
  let Z : Letter.Packet.Field.Radial.interior Q 0 (ball N) := ⟨_,hi⟩
  let L := Letter.Packet.Field.Radial.inward v.system 0 (ball N)
  let M := Magnet.state (normalizedKernel Q) Δ 0
  have hm : ‖M‖ = 1 := v.system.geometry.orthonormal.norm_eq_one _
  have hn : ‖P-Z‖ = lpNorm (mean v.W N f - Low.magnetic ψ
      (fun _ : Fin 1 => 0) (fun _ => i)) 2 (normalizedLaw Q).toMeasure :=
    Lp.norm_toLp _ (((v.cylinder f).mem _ 2).sub h)
  have he : ‖L (Z-P)‖ < ⟪L Z,M⟫ := by
    refine (Letter.Packet.Field.Radial.inward_norm v.system 0 _ _).trans_lt ?_
    rw [norm_sub_rev,hn]
    exact hf.trans_le hu
  intro hzero
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (L (Z-P)) M)
  rw [hm,mul_one] at hh
  have ha := hh.trans_lt he
  rw [map_sub,inner_sub_left,show ⟪L P,M⟫ = 0 from hzero,sub_zero] at ha
  exact lt_irrefl _ ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
