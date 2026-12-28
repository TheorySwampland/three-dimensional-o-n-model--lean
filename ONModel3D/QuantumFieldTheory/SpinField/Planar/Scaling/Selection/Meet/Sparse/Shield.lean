module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform transfer from local report laws through the two complete
path probabilities, with cubic separation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open scoped Classical

theorem Switch.mono {Ω : Type*} {S : Finset Ω} {U V : ℕ → Ω → ℝ}
    {n i : ℕ} {ε δ : ℝ} (h : Switch S U V n i ε) (he : ε ≤ δ) :
    Switch S U V n i δ := by
  obtain ⟨Y, dec, keys, key, cost, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨Y, dec, keys, key, cost, h₁, h₂, h₃, h₄.trans he⟩

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → History}

theorem shield_power (ha : PositiveScale l a) {c C : ℝ} (hc : 0 < c)
    (he : ∀ᶠ s in l, (F s).Shield
      (exp (C * window a s - c * window a s ^ 3))) (R : ℕ) :
    ∀ᶠ s in l, (F s).Shield (a s ^ R) := by
  have ht := ha.window_top.const_mul_atTop hc
  filter_upwards [ha.pos, ha.large, ht.eventually_ge_atTop (C+R), he] with s hp hu hl hs
  have hcost : exp (C * window a s - c * window a s ^ 3) ≤ a s ^ R := by
    have h₁ := mul_le_mul_of_nonneg_right hl (zero_le_one.trans hu)
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hu (by decide : 2 ≤ 3)) hc.le
    calc
      _ ≤ exp ((R:ℝ)*log (a s)) := by
        apply Real.exp_le_exp.mpr
        unfold window at *
        linarith only [h₁, h₂, Nat.cast_nonneg (α := ℝ) R]
      _ = a s ^ R := by rw [Real.exp_natCast_mul, Real.exp_log hp]
  exact fun i hi => ⟨(hs i hi).1.mono hcost, (hs i hi).2.mono hcost⟩

/-- Real path comparison on a sparse log-polynomial list. Both local
marginals at every step must belong to the family controlled by the
strong distance. -/
theorem of_reports {E : Type*} [NormedAddCommGroup E] {y : ι → ℤ → E}
    {w : ι → ℝ} {M B N : ℕ} {L C c : ℝ} {P : ι → Set Report} {u : ι → ℤ → ℝ}
    (h : LocalReports l w M y u L B P) (hL : 0 < L) (hM : 0 < M)
    (hs : Small l (fun s => y s 0) w) (hw : ∀ᶠ s in l, 0 < w s)
    (hu : Envelope l (fun s => L * window a s) w (fun s j => |u s j|))
    (ha : a = scale (fun s => y s 0) w M) (hc : 0 < c)
    (he : ∀ᶠ s in l, (F s).Shield (exp (C * window a s - c * window a s ^ 3)))
    (hl : ∀ᶠ s in l, ((F s).length : ℝ) ≤ window a s ^ N)
    (ht : ∀ᶠ s in l, ∀ i < (F s).length,
      ((F s).step i).joint.data ∈ Report.data '' (P s) ∧
      ((F s).step i).prior.data ∈ Report.data '' (P s)) (R : ℕ) :
    ∀ᶠ s in l, (F s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ R) (a s ^ R) (√(a s)) := by
  subst a
  have hpos := hs.positive hw hM
  apply precise hpos hl _ (shield_power hpos hc he) R
  intro k
  filter_upwards [ht, h.exceptional hL hM hs hw hu (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) k] with s ht' hr
  intro i hi
  obtain ⟨⟨x, hx, he₁⟩, ⟨y, hy, he₂⟩⟩ := ht' i hi
  rw [← he₁, ← he₂]
  exact ⟨hr x hx, hr y hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
