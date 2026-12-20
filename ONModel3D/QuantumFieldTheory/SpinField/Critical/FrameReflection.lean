module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.FrequencyFrame
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Direction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! Reflection positivity yields the transverse real forms. Reflection
symmetry makes the same matrix symmetric at each fixed normal lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState axisReflection diagonalReflection)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

structure FrameReflection (ν : ProbabilityMeasure (SpinConfiguration N))
    (u : Fin 2 → Site) (v : Site) : Prop where
  nonzero : v ≠ 0
  hankel : ∀ (I : Type) [Fintype I] (z : I → Fin 2 → ℤ) (c : I → ℝ),
    HankelPositive (layerCorrelation ν v (transverseSite u ∘ z) c)
  symmetry : ∀ (n : ℕ) (x y : Fin 2 → ℤ),
    spinTwoPoint ν (n • v + (transverseSite u x - transverseSite u y)) =
    spinTwoPoint ν (n • v + (transverseSite u y - transverseSite u x))

private theorem transverse_swap (ht : IsTranslationInvariant ν) {θ : Site → Site}
    (hm : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (h0 : θ 0 = 0) (x y : Site) (he : θ x = -y) : spinTwoPoint ν x = spinTwoPoint ν y := by
  have hi := integral_map hm.aemeasurable (continuous_spin_inner N 0 x).aestronglyMeasurable
  rw [hm.map_eq] at hi
  simp only [Function.comp_apply,h0,he] at hi
  exact hi.trans (spinTwoPoint_neg ht y)

theorem axis_frame (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (i : Fin 3) (u : Fin 2 → Site) (hu : ∀ t, u t i = 0) :
    FrameReflection ν u (Pi.single i 1) := by
  have h (z) : transverseSite u z i = 0 := by
    simp [transverseSite,hu]
  have hc : HasCubicSymmetry ν := hr.cubic
  constructor
  · intro h0
    simpa using congrFun h0 i
  · intro I inst z c
    exact axis_hankel hr hs i _ (fun s => h (z s)) c
  · intro n x y
    apply transverse_swap hr.stationary (hc.axis hr.stationary i 0)
    · ext l
      by_cases hl : l = i <;> simp [axisReflection,hl]
    · funext l
      by_cases hl : l = i <;> simp [axisReflection,hl,h,sub_eq_add_neg,add_comm]

theorem diagonal_frame (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (u : Fin 2 → Site) (hu : ∀ t, u t i + ε * u t j = 0) :
    FrameReflection ν u (diagonalStep i j ε) := by
  have h (z) : transverseSite u z i + ε * transverseSite u z j = 0 := by
    simp only [transverseSite,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_id]
    linear_combination z 0 * hu 0 + z 1 * hu 1
  have hc : HasCubicSymmetry ν := hr.cubic
  constructor
  · intro h0
    simpa [diagonalStep,hij] using congrFun h0 i
  · intro I inst z c
    exact diagonal_hankel hr hs i j hij ε hε _ (fun s => h (z s)) c
  · intro n x y
    apply transverse_swap hr.stationary (hc.diagonal hr.stationary i j hij ε hε 0)
    · ext l
      simp [diagonalReflection]
    · have hx := h x
      have hy := h y
      funext l
      by_cases hl : l = i
      · subst l
        rcases hε with rfl | rfl <;>
          simp [diagonalStep,diagonalReflection,hij,hij.symm] at hx hy ⊢ <;> omega
      by_cases hl' : l = j
      · subst l
        rcases hε with rfl | rfl <;>
          simp [diagonalStep,diagonalReflection,hij,hij.symm] at hx hy ⊢ <;> omega
      · simp [diagonalStep,diagonalReflection,hl,hl',sub_eq_add_neg,add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
