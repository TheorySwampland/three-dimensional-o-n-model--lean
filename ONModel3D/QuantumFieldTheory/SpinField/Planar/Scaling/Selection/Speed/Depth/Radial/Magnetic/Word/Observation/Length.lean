module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Asymptotic

/-! The same small growth exponent pays for both the number of steps and every fixed moment used in the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
open Filter Real Meet
open Chain.Scale.Report (gap)
open scoped Topology
variable {l : Filter ℕ} {a : ℕ → ℝ} {D : ℕ} {v z : ℕ → ℤ → Letters A}
    {Z : Detector A X}

theorem allowance (ha : PositiveScale l a) (D : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ s in l, exp (c*depth a D s) ≤ (a s)⁻¹ := by
  let c := ((D+1:ℝ)*2)⁻¹
  refine ⟨c,by unfold c; positivity,?_⟩
  filter_upwards [ha.upper_depth D,ha.pos,ha.window_top.eventually_ge_atTop 2]
    with s hs hp hw
  conv_rhs => rw [← exp_log hp,← exp_neg]
  rw [exp_le_exp]
  have hD : 0 < (D+1:ℝ)*2 := by positivity
  unfold c
  rw [inv_mul_le_iff₀ hD]
  unfold window at hw hs
  have h₀ : 1-log (a s) ≤ 2 * (-log (a s)) := by linarith
  rw [mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))

theorem length (ha : PositiveScale l a) (hD : 1 ≤ D) (B : ℕ) :
    ∀ᶠ s in l, ∀ n ≤ depth a D s ^ B, (n+1:ℝ)*a s ≤ 1 := by
  obtain ⟨c,hc,h⟩ := allowance ha D
  filter_upwards [ha.pos,h,(top ha hD).eventually (Toll.polynomial B 1 hc)]
    with s hp hs hw n hn
  have ht := (hw n hn).trans hs
  rw [pow_one] at ht
  rw [← one_div] at ht
  rw [← le_div_iff₀ hp]
  exact (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))).trans ht

theorem cheap (ha : PositiveScale l a) (hD : 1 ≤ D) (r : ℕ) :
    ∀ᶠ s in l, Collar.base (depth a D s)^r ≤ a s^r := by
  filter_upwards [ha.pos,lower ha hD] with s hp hs
  refine pow_le_pow_left₀ (Collar.base_pos _).le ?_ _
  rw [Collar.base,← Real.le_log_iff_exp_le hp]
  unfold window at hs
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
