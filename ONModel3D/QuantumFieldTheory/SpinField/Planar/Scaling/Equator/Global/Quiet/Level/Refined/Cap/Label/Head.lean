module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Label.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Balance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two fixed heads have identical first variation at the vacuum in every doubly preparable orthogonal direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label


open Filter MeasureTheory Set Real
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open Corner.Linear (cost FiniteAt)
open Corner.Mix (Admissible Together reading label share twice copy pair pair_sq)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z w Ω : H} {p q a b s t : ℝ}

open Metric
open Cap.Window (head front rear innerForm outerForm)
variable [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ} {i o : ℝ}

theorem scale (P Q R : VonNeumannAlgebra H) (ht : 0 < t) :
    head P Q R M ((t:ℂ) • x) Ω = t^2 * head P Q R M x Ω := by
  simp only [head,Local.rail,Form.exterior,Read.Mix.value_smul _ _ ht,
    Corner.Mix.reading_smul _ _ _ ht,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le]
  ring

theorem difference (hi : M (ball c i) ≤ M (ball c b)) (ho : M (ball c b) ≤ M (ball c o))
    (hΩ : ‖Ω‖ = 1) (hx : x ≠ 0) :
    front M x Ω c b i o - rear M x Ω c b i o =
      Corner.Mix.reading (M (ball c b)) x Ω - Corner.Mix.reading (M (ball c b)).commutant x Ω := by
  have hh := Passage.pair M c hi ho hΩ (norm_direction hx) 1 (fun _ => 0)
  have ht := inv_pos.mpr (norm_pos_iff.mpr hx)
  simp only [outerForm,innerForm,Window.form,other] at hh
  have he : direction x = ((‖x‖⁻¹:ℝ):ℂ) • x := by rw [direction,Complex.ofReal_inv]
  rw [he,scale _ _ _ ht,scale _ _ _ ht,Corner.Mix.reading_smul _ _ _ ht,
    Corner.Mix.reading_smul _ _ _ ht] at hh
  unfold front rear
  apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
  linarith only [hh]

theorem response (hi : M (ball c i) ≤ M (ball c b)) (ho : M (ball c b) ≤ M (ball c o))
    (hm : Approximable (M (ball c b))) (hn : Approximable (M (ball c b)).commutant)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (he : ⟪Ω,x⟫_ℂ = 0)
    (h : Corner.Approx.Rate (M (ball c b)) x Ω)
    (h' : Corner.Approx.Rate (M (ball c b)).commutant x Ω) :
    Tendsto (fun t : ℝ => (front M (Ω+(t:ℂ) • x) Ω c b i o -
      rear M (Ω+(t:ℂ) • x) Ω c b i o)/t) (𝓝[>] 0) (𝓝 0) := by
  have hh := (vanishes hm hΩ hx he h).sub (vanishes hn hΩ hx he h')
  rw [sub_zero] at hh
  refine hh.congr fun t => ?_
  have hz : Ω+(t:ℂ) • x ≠ 0 := by
    intro hz
    have ha := add_sq hΩ hx he t
    rw [hz,norm_zero] at ha
    linarith only [ha,sq_nonneg t]
  rw [difference hi ho hΩ hz,sub_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label
end
