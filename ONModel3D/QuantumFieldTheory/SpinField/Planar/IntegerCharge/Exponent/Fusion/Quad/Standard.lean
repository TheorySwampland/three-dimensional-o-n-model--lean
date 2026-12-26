module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Narrow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Wick

/-! When only one pair is narrow, the other diameter contributes at
least the fixed cutoff to the power α. If neither pair is narrow, the
uniform Wick bound pays for both factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Scaling Scaling.Collision QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

theorem standard (h : Data ν S z μ Δ α) : ∃ C : ℝ, 0 < C ∧ Standard ν z α C := by
  obtain ⟨A,hA,hn⟩ := narrow h
  obtain ⟨B,_,hb⟩ := bounded h
  let t := (1/1024 : ℝ)^α
  have ht : 0 < t := by unfold t; positivity
  let C := max A (max (A/t) (B/t/t))
  have ha : A ≤ C := le_max_left ..
  have hc := hA.trans_le ha
  have ha' : A ≤ C*t := (div_le_iff₀ ht).mp ((le_max_left ..).trans (le_max_right ..))
  have hb' : B ≤ C*t*t := (div_le_iff₀ ht).mp ((div_le_iff₀ ht).mp
    ((le_max_right ..).trans (le_max_right ..)))
  have wide {x y : Point 2} (hx : 1/1024 ≤ d x y) : t ≤ d x y ^ α :=
    Real.rpow_le_rpow (by positivity) hx h.pos.le
  have one {x y u v : Point 2} (hs : Span 1 x y u v) (hu : d u v ≤ 1/1024) :
      F ν z x y u v ≤ C * d x y ^ α * d u v ^ α := by
    obtain ⟨hp,hq⟩ := hn hs hu
    have hv := Real.rpow_nonneg (d_nonneg u v) α
    rcases le_total (d x y) (1/1024) with hx | hx
    · rw [mul_right_comm]
      exact (hq hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hv)
        (Real.rpow_nonneg (d_nonneg x y) α))
    · exact hp.trans (mul_le_mul_of_nonneg_right
        (ha'.trans (mul_le_mul_of_nonneg_left (wide hx) hc.le)) hv)
  refine ⟨C,hc,?_⟩
  intro x y u v hs
  rcases le_total (d u v) (1/1024) with hu | hu
  · exact one hs hu
  rcases le_total (d x y) (1/1024) with hx | hx
  · rw [swap h (hs.cross zero_lt_one), mul_right_comm]
    exact one hs.swap hx
  exact (hb hs).trans (hb'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (wide hx) hc.le)
    (wide hu) ht.le (mul_nonneg hc.le (ht.le.trans (wide hx)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
