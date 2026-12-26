module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Allowed

/-! A fresh layer is sampled independently from a finite family.
The quadratic error is independent of the chosen radii. The linear
error can be made arbitrarily small after fixing the old stack. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter
open Cloud (Stage cluster)
open Collision.Lower (Lowers mean spread)
open Collision.Ring (Stack)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ}
  {Δ c t ε m n : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {e : Bool} {i j : ℕ}

private theorem transfer_error {B : Finset ℝ} {F G : ℝ → ℝ} {x y C : ℝ}
    (hB : 0 < B.card)
    (hf : ∀ r ∈ B, |F r - (x + t * G r)| ≤ C) (hg : |mean B G - y| ≤ ε / (|t|+1)) :
    |mean B F - (x + t*y)| ≤ C + ε := by
  have he : |mean B (fun r => F r - t * G r) - x| ≤ C := by
    refine Lower.mean_close hB fun r hr => ?_
    rw [sub_right_comm, ← sub_add_eq_sub_sub]
    exact hf r hr
  have hm : mean B (fun r => F r - t * G r) = mean B F - t * mean B G := by
    rw [mean,mean,mean,Finset.sum_sub_distrib,← Finset.mul_sum,sub_div,mul_div_assoc]
  rw [hm] at he
  have hq : |t * (mean B G - y)| ≤ ε := by
    rw [abs_mul]
    have ha := (le_div_iff₀ (by positivity)).mp hg
    linarith only [ha,abs_nonneg (mean B G - y)]
  rw [show mean B F - (x + t*y) =
    mean B F - t * mean B G - x + t * (mean B G - y) from by ring]
  exact (abs_add_le ..).trans (add_le_add he hq)

theorem transfer (hs : Fits Q A S) (h : Input ν X z μ Δ) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hc : Room A S c) (hd : Vertical.Dyadic c)
    (e : Bool) (hi : Lowers ν z Δ c i m) (hj : Lowers ν z Δ c j n)
    (ht : Q.M * |t| ≤ 1/16) (ht' : Q.M * |t| + S.total Q.M ≤ Q.T) (d : ℕ)
    (hε : 0 < ε) :
    ∀ᶠ p in spread, ∀ {P N : Legs}, Fresh A e c p.2.2 P N →
      i+j+P.length+N.length ≤ d →
      |mean p.1 (fun r => read ν z (add S e Δ t r) e p.2 P N i j) -
        step ν z S e p.2 P N i j m n t| ≤ cost Q A d * t^2 + ε := by
  obtain ⟨K,hK⟩ := hs.allowed hc e d
  have he : ∀ᶠ p in Lower.phase, ∀ {P N : Legs}, Fresh A e c p.2.2 P N →
      i+j+P.length+N.length ≤ d →
      |read ν z (add S e Δ t p.1) e p.2 P N i j -
        (read ν z S e p.2 P N i j +
          t * test ν z S p.2.2 P N (Vertical.marked e Δ p.1 p.2 i j))| ≤
            cost Q A d * t^2 := by
    rw [Lower.phase,eventually_curry_iff]
    filter_upwards [Lower.radial_pos,Lower.radial_zero.eventually_le_const hc.pos,hs.add e ht ht']
      with r hr hrc hp
    exact single_step hs hc hr hrc hp i j d
  have hmove := Vertical.move h Q.grid hu hb hc.pos hd e hi hj K
    (by positivity : 0 < ε / (|t|+1))
  have hstep := Lower.spread_all (P := fun r a => ∀ {P N : Legs}, Fresh A e c a.2 P N →
    i+j+P.length+N.length ≤ d →
    |read ν z (add S e Δ t r) e a P N i j -
      (read ν z S e a P N i j + t * test ν z S a.2 P N (Vertical.marked e Δ r a i j))| ≤
        cost Q A d * t^2) he
  filter_upwards [Lower.spread_card_pos,Lower.spread_snd.eventually hK,hmove,hstep]
    with p hp hk hm hf P N hP hn
  have hv := hm _ (hk hP (by omega))
  simp only [Vertical.target,map_add,map_smul,smul_eq_mul] at hv
  exact transfer_error hp (fun r hr => hf r hr hP hn) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
