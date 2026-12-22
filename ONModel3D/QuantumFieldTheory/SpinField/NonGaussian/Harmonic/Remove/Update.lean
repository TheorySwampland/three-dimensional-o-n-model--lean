module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Label

/-! A leg exchange alters at most two entries. The comparison uses the exact ratio of their local costs, leaving the remaining factors unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}

theorem degree_update (p : ι → Label) (i : ι) (s : Label) :
    degree (Function.update p i s) + (p i).degree = degree p + s.degree := by
  unfold degree
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun t => (p t).degree) (Finset.mem_univ i),Function.update_self]
  have he := Finset.sum_congr (show Finset.univ.erase i = Finset.univ.erase i from rfl) (f := fun t =>
      (Function.update p i s t).degree) (g := fun t => (p t).degree) fun t ht =>
    congrArg Label.degree (Function.update_of_ne (Finset.mem_erase.mp ht).1 s p)
  rw [he]
  omega

theorem cost_update (hc : Label.fee U B s = c * Label.fee U B (p i)) :
    cost U B (Function.update p i s) = c * cost U B p := by
  unfold cost
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun t => Label.fee U B (p t)) (Finset.mem_univ i),
    Function.update_self,hc,mul_left_comm]
  exact congrArg (c * ·) (congrArg (· * Label.fee U B (p i))
    (Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]))

theorem word_update {A : XY.Charge Site}
    (hc : Label.atom (x i) (y i) s = Label.atom (x i) (y i) (p i) * A) :
    word x y (Function.update p i s) = word x y p * A := by
  unfold word
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun t => Label.atom (x t) (y t) (p t)) (Finset.mem_univ i),
    Function.update_self,hc,mul_assoc]
  exact congrArg (· * (Label.atom (x i) (y i) (p i) * A))
    (Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1])

def Previous (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y : ι → Site) (U B : ℝ)
    (p : ι → Label) := ∀ q, degree q < degree p → Bound ν x y U B q

theorem Previous.pair (h : Previous ν x y U B p) (hne : i ≠ j)
    (hl : s.degree + t.degree < (p i).degree + (p j).degree)
    (hs : Label.atom (x i) (y i) s = Label.atom (x i) (y i) (p i) / evaluation u)
    (ht : Label.atom (x j) (y j) t = Label.atom (x j) (y j) (p j) * evaluation v)
    (hc : Label.fee U B s = c * Label.fee U B (p i))
    (hd : Label.fee U B t = d * Label.fee U B (p j)) :
    corr ν (word x y p * evaluation v / evaluation u) ≤ c*d * cost U B p := by
  let q := Function.update p i s
  have he : q j = p j := Function.update_of_ne hne.symm _ _
  have hn := degree_update p i s
  have hm := degree_update q j t
  rw [he] at hm
  change degree q + _ = _ at hn
  have hb := h (Function.update q j t) (by omega)
  rw [← he] at ht hd
  rw [div_eq_mul_inv] at hs
  rw [Bound,cost_update hd,word_update ht,show q = Function.update p i s from rfl,
    cost_update hc,word_update hs,mul_left_comm d,← mul_assoc c] at hb
  rw [div_eq_mul_inv,mul_right_comm]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
