module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! On the stationary posterior orbit the terminal L² error is
controlled by actual finite lattice visits. The constants come
from the free XY law and are independent of the letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal

open Reference Reading Reading.Orbit MeasureTheory NonGaussian
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem radius_le (k r : ℕ) : Tree.radius k r ≤ k+1 := by
  unfold Tree.radius
  exact Nat.succ_le_succ ((ceilDiv_le_iff_le_mul (width_pos r)).mpr
    (le_mul_of_one_le_left (Nat.zero_le _) (width_pos r)))

theorem residual (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
      {r : ℕ} {K : Channel (width r) A} {q : Letters A}
      (hc : Mixing.Interior K) (hk : K.push q = q) (t n j : ℕ)
      (a : Word A n → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |a x| ≤ B) →
      Tree.radius n (Tree.extent r t) ≤ j →
      (Tree.radius n (Tree.extent r t)+16 ≤ j →
        Tree.Visits ν q.toMeasure id (Tree.power (rule hc) t) j δ) →
        let f := (step hk ^ (t+1)) ((Hilbert.tests q).expand (box n) a)
        ‖f - (source hk).localize (box j) f‖ ≤
          C * (1+(j:ℝ)) * Real.exp (-(c*((j:ℝ)-Tree.radius n (Tree.extent r t)))) * B := by
  obtain ⟨δ,C,c,hδ,hC,he,h⟩ := Tree.localization hν Current.bounded_twist
  refine ⟨δ,C,c,hδ,hC,he,?_⟩
  intro A _ _ _ _ r K q hc hk t n j a B hB ha hn hv f
  let g := (Hilbert.tests q).expand (box n) a
  let G (i : ℕ) : (Site → A) → ℝ := (step hk ^ i) g
  have h₀ : G 0 =ᵐ[q.toMeasure] a ∘ Recovery.Layer.Band.window (box n) :=
    evaluate_word q (box n) a
  have hi : Integrable (G (t+1)) q.toMeasure := (Lp.memLp f).integrable (by norm_num)
  have hm : Measurable (G (t+1)) := (Lp.stronglyMeasurable f).measurable
  apply le_of_sq_le_sq _ (by positivity)
  rw [residual_square hk]
  exact h (G := G) (output hc hk) (iterates hc hk g) h₀
    ⟨measurable_of_finite _,ha⟩ hi hm hn hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal
