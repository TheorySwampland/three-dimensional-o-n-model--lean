module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Weight

/-! A common exponential absorbs the child grid, the single dilation and three scalar price factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

def growth (E W U : ℝ) (k : ℕ) := E^3 * (max 1 W)^(1+k) * (max 1 U)^k

theorem growth_one {E : ℝ} (he : 1 ≤ E) (W U : ℝ) (k : ℕ) : 1 ≤ growth E W U k :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ he) (one_le_pow₀ (le_max_left ..))) (one_le_pow₀ (le_max_left ..))

theorem absorb {E W U V P R : ℝ} {k s l n : ℕ}
    (he : 1 ≤ E) (hw : 0 ≤ W) (hu : 0 ≤ U) (hv : U ≤ V)
    (hp : 0 ≤ P) (hr : P ≤ R) (hs : 0 < s) (hl : l ≤ k*s) (hn : n ≤ s+l) :
    E * W^n * (E * P * (E * U^l)) ≤ growth E W V k ^ s * R := by
  have hE : 0 ≤ E := zero_le_one.trans he
  have hW : 1 ≤ max 1 W := le_max_left ..
  have hV : 1 ≤ max 1 V := le_max_left ..
  have hw' : W^n ≤ (max 1 W)^((1+k)*s) := by
    refine (pow_le_pow_left₀ hw (le_max_right 1 W) n).trans (pow_le_pow_right₀ hW ?_)
    rw [add_mul,one_mul]
    exact hn.trans (Nat.add_le_add le_rfl hl)
  have hu' := (pow_le_pow_left₀ hu (hv.trans (le_max_right 1 V)) l).trans
    (pow_le_pow_right₀ hV hl)
  rw [growth,mul_pow,mul_pow,← pow_mul (max 1 W),← pow_mul (max 1 V)]
  calc
    _ = E^3 * W^n * U^l * P := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul
      (le_self_pow₀ (one_le_pow₀ he) hs.ne') hw' (by positivity) (by positivity)) hu'
      (by positivity) (by positivity)) hr hp (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
