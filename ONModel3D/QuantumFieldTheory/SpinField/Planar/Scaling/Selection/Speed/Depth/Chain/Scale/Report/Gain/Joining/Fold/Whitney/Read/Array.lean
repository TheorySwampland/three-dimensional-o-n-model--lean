module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The product may be read before or after each scalar truncation. A fixed price per observed letter covers the omitted degrees. -/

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

def batch (p : Budget k) (f : ∀ i, I i → Direction) (y : ∀ i, I i) :=
  ∏ i, value k p.t (f i (y i))

omit [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem batch_bound (hf : ∀ i o, testNorm k p.radius (f i o) ≤ p.H) (y : ∀ i, I i) :
    |batch p f y| ≤ p.H^n := by
  rw [batch,abs_prod]
  simpa only [prod_const,card_univ] using Finset.prod_le_prod₀ (s := univ)
    (fun i _ => abs_nonneg (value k p.t (f i (y i))))
    (fun i _ => (bound p.wide k p.t _).trans (hf i (y i)))

theorem batch_row (Q : Model Ω) (P : ∀ i, Kernel Ω (I i))
    (p : Budget k) (f : ∀ i, I i → Direction) :
    row Q (Kernel.independent P) k p.t (batch p f) =
      value k p.t (Q.law (∏ i, report (P i) (fun y => C (value k p.t (f i y))))) := by
  rw [report_independent]
  simp only [row,batch,map_prod]

omit [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem tail (hf : ∀ i o, testNorm k p.radius (f i o) ≤ p.H) (y : ∀ i, I i) :
    |value k p.t (∏ i, f i (y i)) - batch p f y| ≤ p.η*(1+2*p.H)^n := by
  have hx := WordJet.read_product (N := realNorm) (by simp) p.wide p.trunc p.cheap
    univ (fun i => PowerSeries.rescale p.t (f i (y i)))
    (fun i => value k p.t (f i (y i))) (fun _ => p.H)
    (fun i _ => (norm k p.R p.t _).trans_le (hf i (y i)))
    (fun i _ => by rw [value,sub_self,map_zero]; exact p.error)
  rw [← map_prod,prod_const,card_univ,realNorm_eq,abs_sub_comm] at hx
  exact hx

theorem batch_cost (h : Q.Faithful T k p.radius (1/2) p.η)
    (hf : ∀ i o, testNorm k p.radius (f i o) ≤ p.H) :
    |value k p.t (Q.law (∏ i, report (P i) (f i))) - row Q T k p.t (batch p f)| ≤
      4*p.E*(1+2*p.H)^n := by
  have hH := p.sup
  have hη := p.error
  have h₁ := evaluate p.wide h (by norm_num) p.cheap (product_bound p.sup.le hf)
  have h₂ := norm_bound h (by norm_num) p.cheap
    (show 0 ≤ p.η*(1+2*p.H)^n by positivity)
    (a := (fun y => value k p.t (∏ i, f i (y i))) - batch p f) (tail hf)
  have hh := (bound p.wide _ p.t _).trans h₂
  change |row Q T k p.t _| ≤ _ at hh
  rw [row_sub] at hh
  have ht := (abs_add_le _ _).trans (add_le_add h₁ hh)
  rw [sub_add_sub_cancel] at ht
  rw [report_independent]
  have h₃ := mul_le_mul p.unit
    (pow_le_pow_left₀ hH.le (by linarith only [hH] : p.H ≤ 1+2*p.H) n)
    (by positivity) p.nonneg
  have h₄ := mul_le_mul_of_nonneg_right p.relative
    (by positivity : 0 ≤ (1+2*p.H)^n)
  exact ht.trans (by linarith only [h₃,h₄])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
