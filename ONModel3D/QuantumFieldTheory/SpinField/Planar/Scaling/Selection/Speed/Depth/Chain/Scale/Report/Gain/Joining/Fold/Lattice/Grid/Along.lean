module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Grid.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.High
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interpolate the available distant samples at every integer step in each signed direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Filter Real Reference Meet
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open StatisticalMechanics (move)
open Word.Survey (Sheet innerSheet)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m n j N B C M K : ℕ} {e : Site} {x : X} {S : Finset Site}
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {D Z H δ : ℝ}

def Along (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ)
    (U : ℤ → Reference.Expansion ℕ A X) (k : ℕ) :=
  ∀ B M : ℕ, 1 ≤ B → ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ n : ℕ, (n:ℝ) ≤ exp (B*window a s) →
    ∀ f : (↥(box n) → A) → ℝ, (∀ y, |f y| ≤ 1) →
    ∀ e : Site, ‖e‖ ≤ 1 → ∀ j : ℕ, (j:ℝ) ≤ exp (B*window a s) →
      |w (U i) s k x (j • e) f| ≤ a s^M

theorem scale_cost (ha : PositiveScale l a) (d m M : ℕ) :
    ∀ᶠ s in l, ∀ h : ℕ, (h:ℝ) ≤ exp (d*window a s) →
      ((m+1:ℕ):ℝ)*h ≤ exp (((d+1:ℕ):ℝ)*window a s) ∧
      Grid.cost m (m+1) * (a s^(M+1)+(h:ℝ)^(m+1)*a s^((m+1)*d+(M+1))) ≤ a s^M := by
  let b := (m+1)*d
  have hu := ha.growth b (g := fun s => b*window a s) (Filter.Eventually.of_forall fun _ => le_rfl)
  filter_upwards [ha.pos, ha.large, ha.window_top.eventually_ge_atTop ((m+1:ℕ):ℝ), hu,
    absorb ha (Grid.cost m (m+1) * (1+exp b)) M] with s hp hL h₀ hu hc h hh
  refine ⟨growth (Nat.cast_nonneg _) hL le_rfl hh
    (h₀.trans (by linarith [add_one_le_exp (window a s)])),?_⟩
  have hh' : (h:ℝ)^(m+1)*a s^b ≤ exp b := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hh (m+1)) (pow_nonneg hp.le b)).trans ?_
    rw [← exp_natCast_mul, ← mul_assoc,← Nat.cast_mul]
    exact hu
  rw [pow_add (a s) ((m+1)*d),← mul_assoc]
  rw [mul_assoc,add_mul,one_mul] at hc
  exact (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right hh' (pow_nonneg hp.le (M+1))) _) (Grid.cost_pos ..).le).trans hc

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem High.along (ht : High l a T U k m) (ha : PositiveScale l a)
    (hs : Samples l a T U) : Along l a T U k := by
  intro B M hB
  obtain ⟨d,hd,hs⟩ := hs k m B (M+1) hB
  filter_upwards [hs,ht (d+1) ((m+1)*d+(M+1)) (by omega),ha.large,ha.pos,scale_cost ha d m M]
    with s hs ht hl hp hb i hi h₁ h₂ x hx n hn f hf e he j hj
  obtain ⟨h,h₃,h₄,hr⟩ := hs i hi h₁ h₂
  obtain ⟨hN,hc⟩ := hb h h₄
  have h₅ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (show B ≤ d+1 by omega)) (zero_le_one.trans hl)
  have hh : 0 < h := Nat.cast_pos.mp ((exp_pos _).trans_le h₃)
  have hm : j ≤ h := Nat.cast_le (α := ℝ) |>.mp (hj.trans h₃)
  have hu := ht i (hi.trans h₅) h₁ h₂ x hx n (hn.trans (exp_le_exp.mpr h₅)) f hf e he
  let g : ℕ → ℝ := fun t => read (U i) s k x (t • e) f
  have hs' (t : ℕ) (ht : t ≤ m) : |g (t*h) - g 0| ≤ a s^(M+1) := by
    simpa only [g,zero_smul,w] using hr x hx n hn f hf e he t ht
  have hd' (t : ℕ) (ht : t ≤ (m+1)*h) :
      |(fwdDiff 1)^[m+1] g t| ≤ a s^((m+1)*d+(M+1)) :=
    hu t ((Nat.cast_le.mpr ht).trans (by rw [Nat.cast_mul]; exact hN))
  simpa only [g,zero_smul,w] using
    (Grid.bound hh (by positivity) (by positivity) hs' hd' hm).trans hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
