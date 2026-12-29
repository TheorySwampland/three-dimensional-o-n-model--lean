module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sharp axial interpolation with one positive exponential error rate for all endpoint vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp

open Set Filter MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R ε : ℝ}
    {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def displacement (k : ℕ) (j : ℤ) : Site := Pi.single 0 (k:ℤ) + Pi.single 1 j

@[simp] theorem displacement_time (k : ℕ) (j : ℤ) : displacement k j 0 = k := by
  simp [displacement]

@[simp] theorem displacement_first (k : ℕ) (j : ℤ) : displacement k j 1 = j := by
  simp [displacement]

@[simp] theorem displacement_second (k : ℕ) (j : ℤ) : displacement k j 2 = 0 := by
  simp [displacement]

theorem displacement_space (k : ℕ) (j : ℤ) :
    Spectrum.across 0 (displacement k j) = Pi.single (1:Fin 3) j := by
  funext i
  by_cases hi : i = 0
  · simp [hi]
  simp [Spectrum.across,hi,displacement]

omit [CompleteSpace H] in
private theorem contract {x y : H} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (A : H →L[ℂ] H) : ‖inner ℂ x (A y)‖ ≤ ‖A‖ :=
  (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans
    ((A.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)))

theorem coefficient (L : Spectrum.Layer ν 0 H)
    (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ, ∀ x y : H, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        (∀ z : ℂ, (1+ε)*|z.im| ≤ k → ‖f z‖ ≤ 1) ∧
        ∀ j : ℤ, ‖f j - inner ℂ x (L.step (displacement k j) y)‖ ≤
          Real.exp (-(k:ℝ)*η) := by
  obtain ⟨R,hR,hRε⟩ := cutoff hε
  obtain ⟨K,_,_,_,_,_,⟨J⟩⟩ := L.exists_joint
  have hj := J.axial hν (by decide : (1:Fin 3) ≠ 0)
  have hk := J.axial hν (by decide : (2:Fin 3) ≠ 0)
  have hcut := J.cut (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)
    (by decide : (1:Fin 3) ≠ 2) hR hj hk
  let D := J.modes hR hj hk
  let π := J.repLow R
  have hR₀ := zero_lt_one.trans_le hR
  refine ⟨R^(-(1/4:ℝ)),by positivity,?_⟩
  intro k x y hx hy
  refine ⟨_,shift_entire D π k x y,fun z hz => (contract hx hy _).trans
    (strip_norm D π hR hRε hz),fun j => ?_⟩
  have hb := hcut.error (displacement k j) (by simp)
  simp only [displacement_time,displacement_first,displacement_second,Int.cast_zero,
    zero_div,Int.cast_natCast] at hb
  rw [norm_sub_rev,← inner_sub_right,← sub_apply]
  exact (contract hx hy _).trans hb

end Sharp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
