module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Resolution
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-reading estimate with no restriction on the phases of the
initial vector. Resolving the second label before discarding the first
costs only their classical information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event

open Mix
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P Q : VonNeumannAlgebra H} {x : H} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → H} {v : κ → H} {w : ι → κ → H}

def label (x : H) : ℝ := Real.negMulLog (‖x‖^2)

def entropy (F : VonNeumannAlgebra H) (x : H) : ℝ := factorEntropy x F - label x

def classicalInfo (x : H) (u : ι → H) (v : κ → H) (w : ι → κ → H) : ℝ :=
  (∑ i, label (u i)) + (∑ j, label (v j)) - (∑ i, ∑ j, label (w i j)) - label x

theorem entropy_eq (hf : Factor F) (x : H) :
    entropy F x = ‖x‖^2 * factorEntropy (direction x) F := by
  rw [entropy,label,entropy_direction hf x,add_sub_cancel_left]

theorem entropy_nonneg (hf : Factor F) (x : H) : 0 ≤ entropy F x := by
  rw [entropy_eq hf]
  by_cases hx : x = 0
  · simp [hx]
  refine mul_nonneg (sq_nonneg _) ?_
  have h := mutual_nonneg (norm_direction hx) F F.commutant
  rw [hf.full_information (norm_direction hx)] at h
  linarith

theorem value_le (hf : Factor F) (ha : Apart F P) (x : H) :
    value F P x ≤ 2 * entropy F x := by
  rw [entropy_eq hf,mul_left_comm]
  by_cases hx : x = 0
  · simp [hx,value_zero]
  exact mul_le_mul_of_nonneg_left (hf.mutual_le_twice (norm_direction hx) ha) (sq_nonneg _)

theorem Resolves.discard (h : Resolves Q x u) (hp : Factor P) (hq : Factor Q) (hl : P ≤ Q) :
    entropy P x - ∑ i, entropy P (u i) ≤ entropy Q x - ∑ i, entropy Q (u i) := by
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    divergence_mono hp hq hl (h.supported i)
  rw [(h.mono hl).total hp,h.total hq] at hm
  simp only [entropy,Finset.sum_sub_distrib]
  linarith only [hm]

theorem exchange (hp : Factor P) (ha : Resolves P x u) (hb : Resolves P x v)
    (hc : ∀ i, Resolves P (u i) (w i)) (hd : ∀ j, Resolves P (v j) (fun i => w i j)) :
    entropy P x - ∑ i, entropy P (u i) ≤ classicalInfo x u v w +
      ∑ j, (entropy P (v j) - ∑ i, entropy P (w i j)) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (hc i).joint hb hp (ha.supported i) (fun j => (hd j).supported i)
  rw [ha.total hp,Finset.sum_comm] at he
  simp only [fun j => (hd j).total hp,Finset.sum_sub_distrib] at he
  simp only [entropy,classicalInfo,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => label (w i j))]
  linarith only [he]

theorem one_reading [Nontrivial H] (hf : Factor F) (hp : Factor P) (hd : Apart F P)
    (h : Resolves (join F P) x u) : value F P x ≤
      (entropy P x - ∑ i, entropy P (u i)) + 2 * ∑ i, entropy F (u i) := by
  have hm := h.discard hf (hf.join_factor hp hd) (le_join_left F P)
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => value_le hf hd (u i)
  rw [← Finset.mul_sum] at hb
  simp only [value_finite hf hp hd,entropy,label,Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hm hb ⊢
  linarith only [hm,hb]

theorem two_readings [Nontrivial H] (hf : Factor F) (hp : Factor P) (hd : Apart F P)
    (ha : Resolves (join F P) x u) (hb : Resolves P x v)
    (hc : ∀ i, Resolves P (u i) (w i)) (he : ∀ j, Resolves P (v j) (fun i => w i j)) :
    value F P x ≤ classicalInfo x u v w + 2 * ∑ i, entropy F (u i) +
      ∑ j, entropy P (v j) := by
  have hm := exchange hp (ha.mono (le_join_right F P)) hb hc he
  have hk := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    sub_le_self (entropy P (v j)) (Finset.sum_nonneg (s := Finset.univ) fun i _ => entropy_nonneg hp (w i j))
  linarith only [hm,hk,one_reading hf hp hd ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event
end
