module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Product

/-! A fixed finite sum and a fixed number of identical measured denominators preserve all precision estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1300000

open Filter Asymptotics Finset Real WordJet PowerSeries
open Meet (PositiveScale)
open Lag.Recenter (room room_positive pay_room)
open Selection.Path.Move (Agree)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ}
    {p q p' q' : σ → Direction} {P Q : ℕ}

theorem constant {r : σ → ℝ} (hr : r =O[f] debit a P) :
    Compared f a (fun u => C (r u)) (fun u => C (r u)) := by
  have h : Cost f a (fun u => C (r u)) P := by
    intro k
    refine hr.norm_left.congr_left fun u => ?_
    rw [testNorm,radius_C,realNorm_eq,Real.norm_eq_abs]
  exact ⟨⟨P,h⟩,⟨P,h⟩,Agree.refl _⟩

theorem numeric (f : Filter σ) (a : σ → ℝ) (r : ℝ) :
    Compared f a (fun _ => C r) (fun _ => C r) := by
  have h : (fun _ => r) =O[f] debit a 0 := by
    refine (isBigO_const_const r (one_ne_zero : (1:ℝ) ≠ 0) f).congr_right fun u => ?_
    rw [debit,pow_zero,inv_one]
  exact constant h

theorem power (h : Compared f a p q) (ha : PositiveScale f a) (n : ℕ) :
    Compared f a (p^n) (q^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    have h₁ := numeric f a 1
    simp only [map_one] at h₁
    exact h₁
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h ha

theorem sum {ι : Type*} {s : Finset ι} {p q : ι → σ → Direction}
    (h : ∀ i ∈ s, Compared f a (p i) (q i)) (ha : PositiveScale f a) :
    Compared f a (fun u => ∑ i ∈ s, p i u) (fun u => ∑ i ∈ s, q i u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa only [map_zero] using numeric f a 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add
      (ih fun j hj => h j (mem_insert_of_mem hj)) ha

theorem Compared.bound (h : Compared f a p q) (ha : PositiveScale f a) (M : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ u in f, |value p k u - value q k u| ≤ a u^M := by
  filter_upwards [h.read (M+1)] with k hk
  obtain ⟨C,hC,hb⟩ := hk.exists_pos
  filter_upwards [ha.pos,hb.bound,(ha.zero.const_mul C).eventually_le_const
    (by simp : C*0 < 1)] with u hu he hc
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg hu.le _),pow_succ',← mul_assoc] at he
  exact he.trans (mul_le_of_le_one_left (pow_nonneg hu.le _) hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
