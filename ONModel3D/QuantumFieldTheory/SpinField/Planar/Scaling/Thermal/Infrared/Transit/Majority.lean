module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Anchor

/-! Only the excess-one part of an oriented packet can
contribute to the first odd power. Its coefficient was chosen
independently of the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation Stress.Fusion
open Collision.Ring (spinUnit factor link Stack)
open Harmonic.Spatial (index point)
open Stress.Fusion.Charge (reading representative_limit)
open Length.Return (Path Active Control)
open Bond (price)
open scoped Topology

open Stress.Fusion.Odd (shrink)
open QFTInfra.CFT

variable {ν : Path} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {A B P N P' N' : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν z K Δ c u)

variable (hk : Conformal K Δ) (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y)

include h hk hK in
theorem majority (hΔ : 0 < Δ) (ha : (A ++ B).Nodup) (hl : B.length < A.length) :
    ∃ L : ℝ, ∀ P N : List (Point 2), (0 :: (P ++ N)).Nodup →
      Tendsto (fun s : ℝ => s ^ (((A.length:ℝ) + B.length - 1) * Δ) *
        reading K c (shrink s A ++ P) (shrink s B ++ N)) (𝓝[>] 0)
        (𝓝 (L * reading K c (0::P) N)) := by
  by_cases he : A.length = B.length + 1
  · obtain ⟨L,hL⟩ := h.anchor_limit hk hK ha he
    refine ⟨L, fun P N hs => ?_⟩
    have ht := (h.difference hs ha he).add (hL.mul_const (reading K c (0::P) N))
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    change 0 < s at hs'
    rw [Stress.Fusion.Odd.residual,mul_sub,← mul_assoc,sub_add_cancel,← Real.rpow_mul_natCast hs'.le]
    rw [show 2*Δ*(B.length : ℝ) = ((A.length:ℝ) + B.length - 1) * Δ by
      rw [he]; push_cast; ring]
  refine ⟨0,fun P N hs => ?_⟩
  rw [zero_mul]
  have hh : (B.length:ℝ) + 1 < A.length := by
    exact_mod_cast (show B.length + 1 < A.length by omega)
  apply h.higher ha hs
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right (by linarith only [hh]) hΔ

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
