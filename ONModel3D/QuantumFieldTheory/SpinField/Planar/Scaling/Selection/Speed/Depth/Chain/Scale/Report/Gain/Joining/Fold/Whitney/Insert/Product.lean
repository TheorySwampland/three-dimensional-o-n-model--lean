module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare finite products by reading at a common degree. The missing triangle is paid by the same reserved radius on each side. -/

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

theorem Cost.product (h : Cost f a p P) (g : Cost f a q Q) (ha : PositiveScale f a) :
    Agree f a (value p * value q) (value (p*q)) := by
  intro N
  filter_upwards [eventually_ge_atTop (4*(N+(P+Q)))] with k hk
  have hs : (fun u => room a u ^ (k+1)) =O[f] fun u => a u^(N+(P+Q)) := by
    refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) (pay_room ha _)
    filter_upwards [(room_positive ha).pos,(room_positive ha).zero.eventually_le_const one_pos]
      with u hu hv
    simp only [Real.norm_of_nonneg (pow_nonneg hu.le _)]
    exact pow_le_pow_of_le_one hu.le hv (by omega)
  have ht := ((h k).mul (g k)).congr_right (congrFun (debit_mul a P Q))
  refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_)
    ((hs.mul ht).congr' EventuallyEq.rfl (debit_pay ha N (P+Q)))
  filter_upwards [room_large ha] with u hu
  rw [Real.norm_eq_abs]
  have hh := read_mul_error realNorm k hu (p u) (q u)
  rw [inv_inv] at hh
  exact hh

theorem mul_agree {r s r' s' : ℕ → σ → ℝ} (ha : PositiveScale f a)
    (h : Agree f a r r') (g : Agree f a s s')
    (hr : ∀ k, r k =O[f] debit a P) (hs : ∀ k, s' k =O[f] debit a Q) :
    Agree f a (r*s) (r'*s') := by
  intro N
  filter_upwards [h (N+Q),g (N+P)] with k h₁ h₂
  have hr₀ := (h₂.mul (hr k)).congr' EventuallyEq.rfl (debit_pay ha N P)
  have hs₀ := (h₁.mul (hs k)).congr' EventuallyEq.rfl (debit_pay ha N Q)
  refine (hr₀.add hs₀).congr_left fun u => ?_
  simp only [Pi.mul_apply]
  ring

structure Compared (f : Filter σ) (a : σ → ℝ) (p q : σ → Direction) : Prop where
  left : ∃ P, Cost f a p P
  right : ∃ Q, Cost f a q Q
  read : Agree f a (value p) (value q)

theorem Compared.mul (h : Compared f a p p') (g : Compared f a q q')
    (ha : PositiveScale f a) : Compared f a (p*q) (p'*q') := by
  obtain ⟨P,hp⟩ := h.left
  obtain ⟨Q,hq⟩ := g.left
  obtain ⟨P',hp'⟩ := h.right
  obtain ⟨Q',hq'⟩ := g.right
  exact ⟨⟨_,hp.mul hq⟩,⟨_,hp'.mul hq'⟩,(hp.product hq ha).symm.trans
    ((mul_agree ha h.read g.read (hp.read ha) (hq'.read ha)).trans (hp'.product hq' ha))⟩

theorem Compared.add (h : Compared f a p p') (g : Compared f a q q')
    (ha : PositiveScale f a) : Compared f a (p+q) (p'+q') := by
  have sum {r s} (hr : ∃ P, Cost f a r P) (hs : ∃ Q, Cost f a s Q) :
      ∃ P, Cost f a (r+s) P := by
    obtain ⟨P,hP⟩ := hr
    obtain ⟨Q,hQ⟩ := hs
    exact ⟨max P Q,(hP.raise ha (le_max_left ..)).add (hQ.raise ha (le_max_right ..))⟩
  have he (r s : σ → Direction) : value (r+s) = value r + value s :=
    funext fun _ => funext fun _ => read_add ..
  exact ⟨sum h.left g.left,sum h.right g.right,by rw [he,he]; exact h.read.add g.read⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
