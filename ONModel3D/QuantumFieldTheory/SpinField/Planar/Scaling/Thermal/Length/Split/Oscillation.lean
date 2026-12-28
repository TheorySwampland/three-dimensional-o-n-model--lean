module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Triangle

/-! Normalize one end by the same remote two-point function along
the whole path. The oscillation of the resulting quotient is
controlled by the split pair of the two moving ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open NonGaussian Bridge
open Return (Active)
open Collision (State)

variable {ν : State} {x u v w : Site} {G K L W q : ℝ}

/-- The same remote comparison is used on the path and on all
the auxiliary sites that witness a visit. -/
structure Remote (ν : State) (x : Site) (K G : ℝ) (w : Site) : Prop where
  lower : G ≤ K * twoPoint ν (x-w)
  upper : twoPoint ν (x-w) ≤ K * G

def reading (ν : State) (x y u : Site) (q : ℝ) (v : Site) : ℝ :=
  fourPoint ν x y u v * q / twoPoint ν (x-v)

private theorem one_sided (hν : Active ν) (x y u v w : Site) (hq : 0 ≤ q) :
    reading ν x y u q v - reading ν x y u q w ≤
      fourPoint ν x y v w * q * twoPoint ν (x-u) /
        (twoPoint ν (x-v) * twoPoint ν (x-w)) := by
  have hv := hν.twoPoint_pos (x-v)
  have hw := hν.twoPoint_pos (x-w)
  have ht := triangle hν x y u v w
  rw [fourPoint_comm_right ν x y w v] at ht
  unfold reading
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht hq]

theorem oscillation (hν : Active ν) (y : Site) (hq : 0 ≤ q) (hK : 0 < K)
    (hG : 0 < G) (hL : 0 < L) (hW : 0 < W) (hu : Remote ν x K G u)
    (hv : Remote ν x K G v) (hw : Remote ν x K G w)
    (h : fourPoint ν x y v w * q ≤ L * G * W) :
    |reading ν x y u q v - reading ν x y u q w| ≤ L * K^3 * W := by
  have hf : fourPoint ν x y v w * q * twoPoint ν (x-u) /
      (twoPoint ν (x-v) * twoPoint ν (x-w)) ≤ L * K^3 * W := by
    rw [div_le_iff₀ (mul_pos (hν.twoPoint_pos _) (hν.twoPoint_pos _))]
    calc
      _ ≤ L * G * W * (K * G) := mul_le_mul h hu.upper (hν.twoPoint_nonneg _) (by positivity)
      _ = L * K * W * (G * G) := by ring
      _ ≤ L * K * W * (K * twoPoint ν (x-v) * (K * twoPoint ν (x-w))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hv.lower hw.lower hG.le (hG.le.trans hv.lower))
          (by positivity)
      _ = _ := by ring
  refine abs_sub_le_iff.mpr ⟨(one_sided hν x y u v w hq).trans hf,?_⟩
  have h' := one_sided hν x y u w v hq
  rw [fourPoint_comm_right ν x y w v, mul_comm (twoPoint ν (x-w))] at h'
  exact h'.trans hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
