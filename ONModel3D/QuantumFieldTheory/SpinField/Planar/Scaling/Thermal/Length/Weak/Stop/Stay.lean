module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Kernel

/-! The unnormalized integral for a single stay. The integration
variable is the new squared radius, so a split of the interval will
implement a stop even in the middle of the stay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E D : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (a : I) (r : I → ℝ)
    {F H : (I → ℝ) → ℝ≥0∞}

def Z (r : I → ℝ) := ENNReal.ofReal (vacuum G r)

omit [DecidableEq I] in
theorem Z_pos : 0 < Z G r := ENNReal.ofReal_pos.mpr (vacuum_pos G r)

omit [DecidableEq I] in
theorem Z_finite : Z G r ≠ ⊤ := ENNReal.ofReal_ne_top

def stay (F : (I → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo 0 (r a), F (Function.update r a t) * Z G (Function.update r a t)

omit [Fintype I] in
theorem update_cts : Continuous (Function.update r a) := by
  apply continuous_pi
  intro i
  by_cases h : i = a
  · simp only [h,Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne h]
    exact continuous_const

theorem measurable_stay (hf : Measurable F) :
    Measurable (fun t => F (Function.update r a t) * Z G (Function.update r a t)) :=
  (hf.comp (update_cts a r).measurable).mul
    ((continuous_vacuum G).measurable.ennreal_ofReal.comp (update_cts a r).measurable)

theorem stay_add (hf : Measurable F) (H : (I → ℝ) → ℝ≥0∞) :
    stay G a r (fun s => F s + H s) = stay G a r F + stay G a r H := by
  simp only [stay,add_mul]
  exact lintegral_add_left (measurable_stay G a r hf) _

theorem stay_mul (hf : Measurable F) (c : ℝ≥0∞) :
    stay G a r (fun s => c * F s) = c * stay G a r F := by
  simp only [stay,mul_assoc]
  exact lintegral_const_mul _ (measurable_stay G a r hf)

theorem stay_sum (T : Finset D) {K : D → (I → ℝ) → ℝ≥0∞}
    (hk : ∀ i, Measurable (K i)) :
    stay G a r (fun s => ∑ i ∈ T, K i s) = ∑ i ∈ T, stay G a r (K i) := by
  simp only [stay,Finset.sum_mul]
  exact lintegral_finsetSum T (fun i _ => measurable_stay G a r (hk i))

theorem single (j : I) (F : (I → ℝ) → ℝ≥0∞) :
    arrival G r a j [a] (fun h => F (h 0)) * Z G r =
      ENNReal.ofReal (G.jump a j) * stay G a r F := by
  rw [arrival,ite_eq_left (by simp),← show Z G r = ENNReal.ofReal (vacuum G r) from rfl,
      ENNReal.div_mul_cancel (Z_pos G r).ne' (Z_finite G r)]
  rfl

def nextStep (H : I → (I → ℝ) → ℝ≥0∞) :=
  ∑ j, arrival G r a j [a] (fun h => H j (h 0))

def move (H : I → (I → ℝ) → ℝ≥0∞) (s : I → ℝ) :=
  ∑ j, ENNReal.ofReal (G.jump a j) * H j s

theorem nextStep_eq {H : I → (I → ℝ) → ℝ≥0∞} (hh : ∀ j, Measurable (H j)) :
    nextStep G a r H * Z G r = stay G a r (move G a H) := by
  unfold move
  rw [nextStep,Finset.sum_mul,stay_sum G a r _
    (K := fun j s => ENNReal.ofReal (G.jump a j) * H j s)
    (fun j => (hh j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => (single G a r j _).trans (stay_mul G a r (hh j) _).symm

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
