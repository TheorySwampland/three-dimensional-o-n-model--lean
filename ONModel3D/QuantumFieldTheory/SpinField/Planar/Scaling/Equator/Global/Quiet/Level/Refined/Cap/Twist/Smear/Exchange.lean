module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Period
import Mathlib.Tactic.Ring

/-! Let the interval expand without choosing a global sequence of approximating vectors. A common real orbit gives the full imaginary period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

variable {a b : ℝ → ℂ} {A B : ℝ} {m : ℕ} {X Y : H}

variable {ε : ℝ → ℝ}

theorem exchange (hn : 0 < n) (ha : Moderate a) (hb : Moderate b)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ L : ℝ in atTop, ∃ x y X Y : H, Evidence S v n z L A B m (ε L) a b x y X Y) :
    test a n (z-height) = test b n (z+height) := by
  have hu := (tendsto_average ha hn (z-height)).sub (tendsto_average hb hn (z+height))
  have hr := (((negligible_nat (by norm_num : (0:ℝ)<1/8) A B m).add
    (hε.const_mul (budget n z))).const_mul 2).add hε
  simp only [mul_zero,add_zero] at hr
  rw [← sub_eq_zero,← norm_eq_zero]
  refine tendsto_nhds_unique hu.norm (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hr)
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with L hL he
  obtain ⟨_,_,_,_,e⟩ := he
  exact e.comparison ha hb hL

theorem periodic (hn : 0 < n) (ha : Moderate a)
    (h : ∀ z : ℂ, ∃ (A B : ℝ) (m : ℕ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop, ∃ x y X Y : H, Evidence S v n z L A B m (ε L) a a x y X Y) :
    Function.Periodic (test a n) ((2:ℂ)*π*I) := by
  have h₁ : Function.Periodic (test a n) ((2:ℂ)*((π/2:ℝ):ℂ)*I) := by
    apply period
    intro z
    obtain ⟨A,B,m,ε,hε,he⟩ := h z
    exact (exchange hn ha ha hε he).symm
  intro z
  let p := (2:ℂ)*((π/2:ℝ):ℂ)*I
  rw [show z + 2*π*I = z + p + p by unfold p; push_cast; ring]
  exact (h₁ (z+p)).trans (h₁ z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
