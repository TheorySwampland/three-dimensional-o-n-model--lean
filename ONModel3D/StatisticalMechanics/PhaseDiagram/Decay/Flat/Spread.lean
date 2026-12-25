module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PointDecay
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Reconstruction

/-! The two-point function in units of the box sum changes little over a
small fraction of the distance, os/envelope.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian (Mesh.Input)
open MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The density of the box sum at the radius `R`. -/
def density (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  susceptibility ν R / (R:ℝ)^3

theorem density_pos (hi : Mesh.Input ν) {R : ℕ} (hR : 0 < R) : 0 < density ν R :=
  div_pos (susceptibility_pos hi.positive.twoPoint_nonneg R) (by positivity)

theorem spread (hi : Mesh.Input ν) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ C, 0 < C ∧ ∀ R : ℕ, 16 ≤ a * R → ∀ x w : Site, a * R ≤ dist x 0 →
      20 * dist w 0 ≤ a * R →
      |spinTwoPoint ν (x+w) - spinTwoPoint ν x| ≤ C * (dist w 0 / R) * density ν R := by
  have hg := hi.positive.twoPoint_nonneg
  have hC := pointDecayConstant_pos
  refine ⟨5 * pointDecayConstant * (16/a)^4,by positivity,fun R hR x w hx hw => ?_⟩
  have hR0 : (0:ℝ) < R := by
    by_contra h
    nlinarith [not_lt.mp h]
  let b := ⌊a * R / 8⌋₊
  have hb1 : (b:ℝ) ≤ a * R / 8 := Nat.floor_le (by positivity)
  have hb2 : a * R / 16 ≤ b := by
    have := Nat.lt_floor_add_one (a * R / 8)
    simp only [b]
    linarith
  have hb0 : (0:ℝ) < b := by linarith
  have hbR : b ≤ R := by
    have : (b:ℝ) ≤ R := by nlinarith
    exact_mod_cast this
  have hX := susceptibility_mono hg hbR
  have hX0 := susceptibility_pos hg R
  have hX1 := (susceptibility_pos hg b).le
  have hM (y : Site) (hy : (b:ℝ) ≤ dist y 0) :=
    spinTwoPoint_decay hi.reflected hi.symmetric hg (l := b) (by exact_mod_cast hb0) hy
  have h := spinTwoPoint_displacement (x := x) (w := w) hi.reflected hi.symmetric hg
    (by positivity) hM (by linarith)
  refine h.trans ?_
  have h1 : pointDecayConstant * susceptibility ν b / (b:ℝ)^3 / ((b:ℝ)+1) ≤
      pointDecayConstant * susceptibility ν R / (a * R / 16)^4 := by
    rw [div_div]
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hX hC.le) (by positivity) ?_
    calc (a * R / 16)^4 = (a * R / 16)^3 * (a * R / 16) := by ring
      _ ≤ (b:ℝ)^3 * ((b:ℝ)+1) := mul_le_mul (pow_le_pow_left₀ (by positivity) hb2 3)
          (by linarith) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  unfold density
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
