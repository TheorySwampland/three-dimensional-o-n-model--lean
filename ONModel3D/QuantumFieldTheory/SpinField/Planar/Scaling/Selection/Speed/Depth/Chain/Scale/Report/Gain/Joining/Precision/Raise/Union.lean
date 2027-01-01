module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Charge

/-! Pay for the choices of occupied sites and the restoration in the same support exponent. -/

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

theorem packet_fee {C B t : ℝ} {s n : ℕ} (hs : 0 < s) (hn : n ≤ s)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (ht : 0 ≤ t) :
    2 * (2^n * (Cluster.price q C s n * t^n)) + Cluster.price q B s n * t^n ≤
      Cluster.price q (6 * max C B) s n * t^n := by
  have hh : 2 * ((2:ℝ)^n * C^s) + B^s ≤ (6 * max C B)^s := by
    have h₁ := pow_le_pow_left₀ hc (le_max_left C B) s
    have h₂ := pow_le_pow_left₀ hb (le_max_right C B) s
    have h₃ : (2:ℝ)^n ≤ 2^s := pow_le_pow_right₀ (by norm_num) hn
    have h₄ : (3:ℝ) ≤ 3^s := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num)
        (show 1 ≤ s from hs)
    have hm := pow_nonneg (hc.trans (le_max_left C B)) s
    calc
      _ ≤ 2 * (2^s * max C B ^ s) + 2^s * max C B ^ s :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul h₃ h₁ (pow_nonneg hc s) (by positivity)) zero_le_two)
          (h₂.trans (le_mul_of_one_le_left hm (one_le_pow₀ (by norm_num))))
      _ = 3 * (2^s * max C B ^ s) := by ring
      _ ≤ 3^s * (2^s * max C B ^ s) :=
        mul_le_mul_of_nonneg_right h₄ (mul_nonneg (by positivity) hm)
      _ = _ := by rw [show (6:ℝ) = 3*2 by norm_num,mul_pow,mul_pow]; ring
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ ((q^2)^(s-n))⁻¹ by positivity))
    (pow_nonneg ht n)
  unfold Cluster.price
  convert he using 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
