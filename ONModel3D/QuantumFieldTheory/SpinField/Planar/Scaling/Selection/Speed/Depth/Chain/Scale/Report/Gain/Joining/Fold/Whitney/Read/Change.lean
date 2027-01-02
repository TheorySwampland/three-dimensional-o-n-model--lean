module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Array
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge each modified leg against its actual marginal, then apply the sparse shift once to the whole bounded product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {I : ι → Type}
    [∀ i, Fintype (I i)] {k : ℕ}
    {Q Q' : Model Ω} {P : ∀ i, Kernel Ω (I i)}
    {f g : ∀ i, I i → Direction} {p : Budget k}
local notation "n" => Fintype.card ι
local notation "T" => Kernel.independent P

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem constant_bound (hf : ∀ i o, testNorm k p.radius (f i o) ≤ p.H)
    (i : ι) (o : I i) : testNorm k p.radius (C (value k p.t (f i o))) ≤ p.H := by
  rw [testNorm,radius_C,realNorm_eq]
  exact (bound p.wide k p.t _).trans (hf i o)

theorem change (h : Q.Faithful T k p.radius (1/2) p.η) (hs : Similar Q Q' T k p.t p.η)
    (hf : ∀ i o, testNorm k p.radius (f i o) ≤ p.H)
    (hg : ∀ i o, testNorm k p.radius (g i o) ≤ p.H)
    (hc : ∀ i, mass Q (P i) (readout p (f i)-readout p (g i)) ≤ 22*p.E) :
    |row Q T k p.t (batch p f) - row Q' T k p.t (batch p g)| ≤
      (33*(n:ℝ)+3)*p.E*p.H^n := by
  have hh := change_average Q P h
    (fun i o => C (value k p.t (f i o))) (fun i o => C (value k p.t (g i o)))
    p.clip (by norm_num) (constant_bound hf) (constant_bound hg) (ε := 22*p.E) (fun i => by
      simp only [Model.fare,Pi.sub_apply,← map_sub,testNorm,radius_C,realNorm_eq]
      exact hc i)
  have ht := (bound p.wide _ p.t _).trans hh
  rw [Read.sub,← batch_row,← batch_row] at ht
  have hu := hs.scale (pow_pos p.sup _) (batch_bound hg)
  have hv := (abs_add_le _ _).trans (add_le_add ht hu)
  rw [sub_add_sub_cancel] at hv
  exact hv.trans (by linarith only [mul_le_mul_of_nonneg_right p.relative (pow_nonneg p.sup.le n)])

theorem joint (h : Q.Faithful T k p.radius (1/2) p.η)
    (h' : Q'.Faithful T k p.radius (1/2) p.η) (hs : Similar Q Q' T k p.t p.η)
    (hf : ∀ i o, testNorm k p.radius (f i o) ≤ p.H)
    (hg : ∀ i o, testNorm k p.radius (g i o) ≤ p.H)
    (hc : ∀ i, mass Q (P i) (readout p (f i)-readout p (g i)) ≤ 22*p.E) :
    |value k p.t (Q.law (∏ i, report (P i) (f i))) -
      value k p.t (Q'.law (∏ i, report (P i) (g i)))| ≤ p.E*(48*(1+2*p.H))^(n+1) := by
  have hh := batch_cost h' hg
  rw [abs_sub_comm] at hh
  have ht := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (batch_cost h hf) (change h hs hf hg hc))) hh)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at ht
  have hs₀ := p.sup
  have he := p.nonneg
  have h₁ : 1 ≤ 1+2*p.H := le_add_of_nonneg_right (by positivity)
  have h₂ := pow_le_pow_left₀ hs₀.le (by linarith only [hs₀] : p.H ≤ 1+2*p.H) n
  have h₃ : (1+2*p.H)^n ≤ (1+2*p.H)^(n+1) := pow_le_pow_right₀ h₁ (Nat.le_succ n)
  have hn : (n:ℝ)+1 ≤ (48:ℝ)^n := by
    exact_mod_cast (show n+1 ≤ 48^n from (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) _))
  have hu := mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (33*(n:ℝ)+3)*p.E)
  have hd : 8+(33*(n:ℝ)+3) ≤ (48:ℝ)^(n+1) := by
    rw [pow_succ]
    linarith only [hn,Nat.cast_nonneg (α := ℝ) n]
  rw [mul_pow]
  have hc' := mul_le_mul_of_nonneg_left (mul_le_mul hd h₃ (by positivity) (by positivity)) he
  exact ht.trans (by linarith only [hu,hc'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
