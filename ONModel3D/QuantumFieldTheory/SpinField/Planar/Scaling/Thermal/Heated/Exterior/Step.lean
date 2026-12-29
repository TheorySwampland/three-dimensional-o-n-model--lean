module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Vertex

/-! First-step equations with the exterior clock held fixed.
The comparison uses one reading on the smaller graph and a single
weighted endpoint sum on the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian Bridge Bridge.Sector
open Function (update)

variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    (g : Graph I E) (o : I) (p n : I → ℕ) (w : I → ℝ) (C : ℝ)
    {i : I} {q Q : I → ℝ}

def word (b : ℝ) (i : I) (q : I → ℝ) := tagged g (hold o b q) (p + Pi.single i 1) n

def stop (b : ℝ) (i : I) (q : I → ℝ) :=
  vacuum g (hold o b q) * terminal g (hold o b q) p n i

def majorant (i : I) (q : I → ℝ) :=
  word g o p n 0 i q * C + endpoint g (hold o 1 q) w i

def payment (i : I) (q : I → ℝ) :=
  stop g o p n 0 i q * C + vacuum g (hold o 1 q) * w i

theorem continuous_word (b : ℝ) (i : I) : Continuous (word g o p n b i) :=
  (continuous_tagged _ _ _).comp (continuous_hold o b)

theorem continuous_stop (b : ℝ) (i : I) : Continuous (stop g o p n b i) :=
  ((continuous_vacuum g).mul (continuous_terminal _ _ _ _)).comp (continuous_hold o b)

theorem continuous_majorant (i : I) : Continuous (majorant g o p n w C i) :=
  ((continuous_word g o p n 0 i).mul continuous_const).add
    ((continuous_endpoint g w i).comp (continuous_hold o 1))

theorem continuous_payment (i : I) : Continuous (payment g o p n w C i) :=
  ((continuous_stop g o p n 0 i).mul continuous_const).add
    (((continuous_vacuum g).comp (continuous_hold o 1)).mul continuous_const)

theorem word_step {b : ℝ} (hb : 0 ≤ b) (hi : i ≠ o) (hq : 0 ≤ q) :
    word g o p n b i q =
      (∫ t in (0:ℝ)..q i, stop g o p n b i (update q i t)) +
      ∑ j, g.jump i j * ∫ t in (0:ℝ)..q i, word g o p n b j (update q i t) := by
  rw [word,tagged_terminal_step g _ (hold_nonneg o hq hb)]
  simp only [word,stop,hold_ne o hi,hold_update o hi]

theorem majorant_step (hi : i ≠ o) (hq : 0 ≤ q) :
    majorant g o p n w C i q =
      (∫ t in (0:ℝ)..q i, payment g o p n w C i (update q i t)) +
      ∑ j, g.jump i j * ∫ t in (0:ℝ)..q i, majorant g o p n w C j (update q i t) := by
  rw [majorant,word_step g o p n le_rfl hi hq,
    endpoint_step g _ (hold_nonneg o hq zero_le_one),hold_ne o hi,add_mul,add_add_add_comm]
  simp only [hold_update o hi]
  congr 1
  · have hu := continuous_section q i
    have ha := (((continuous_stop g o p n 0 i).comp hu).mul
      (continuous_const (y := C))).intervalIntegrable (μ := MeasureTheory.volume) 0 (q i)
    have hb := (((continuous_vacuum g).comp ((continuous_hold o 1).comp hu)).mul
      (continuous_const (y := w i))).intervalIntegrable (μ := MeasureTheory.volume) 0 (q i)
    unfold payment
    rw [← intervalIntegral.integral_mul_const,intervalIntegral.integral_add]
    · exact ha
    exact hb
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu := continuous_section q i
  have ha := (((continuous_word g o p n 0 j).comp hu).mul
    (continuous_const (y := C))).intervalIntegrable (μ := MeasureTheory.volume) 0 (q i)
  have hb := ((continuous_endpoint g w j).comp ((continuous_hold o 1).comp hu)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (q i)
  unfold majorant
  rw [mul_assoc,← mul_add,← intervalIntegral.integral_mul_const,intervalIntegral.integral_add]
  · exact ha
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
