module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Forest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A prediction at the current wall pays for local tests inside the next wall. Its small fixed weight is chosen before the perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}

variable {β : ℝ}

structure Reserve (q M : ℝ) (a : Rate) (L D ε β δ : ℝ) : Prop where
  actual : 0 < q
  fixed : 1 ≤ M
  rate : Balance a L D ε
  room : 0 < β
  small : 0 < δ
  next : q+β*M ≤ a.q
  first : (1+β)*M ≤ D
  inner : M ≤ D*β
  margin : (1+β)*δ ≤ ε

namespace Reserve

theorem choose (hq : 0 < q) (hr : q < r) (hr' : r ≤ 1) (hM : 1 ≤ M) (hC : 1 ≤ C) :
    ∃ a : Rate, a.r = r ∧ a.C = C ∧ ∃ L D ε β δ, Reserve q M a L D ε β δ := by
  have hp := zero_lt_one.trans_le hM
  let b := (q+r)/2
  have hb : q < b := by unfold b; linarith only [hr]
  let t := (b-q)/M
  have ht : 0 < t := div_pos (sub_pos.mpr hb) hp
  let D := max ((1+t)*M) (M/t)
  have hm : 1 ≤ D := hM.trans ((le_mul_of_one_le_left hp.le
    (le_add_of_nonneg_right ht.le)).trans (le_max_left ..))
  obtain ⟨a,ha,h₁,h₂,L,ε,he⟩ := Balance.choose (hq.trans hb)
    (by unfold b; linarith only [hr] : b < r) hr' hm hC
  have hs : 0 < 1+t := by positivity
  refine ⟨a,h₁,h₂,L,D,ε,t,ε/(1+t),hq,hM,he,ht,div_pos he.small hs,?_,le_max_left ..,
    (div_le_iff₀ ht).mp (le_max_right ..),(mul_div_cancel₀ _ hs.ne').le⟩
  rw [ha,show t*M=b-q from div_mul_cancel₀ _ hp.ne']
  linarith only

def mixed (β u p : ℝ) := p + β*u

variable {w w' u u' p p' : ℝ}
    (h : Reserve q M a L D ε β δ)

include h

theorem open_cost (hz : 0 ≤ z) (hη : 0 ≤ η)
    (hw : w ≤ M*z + η) (hu : u ≤ M*z + η) (hp : p ≤ M*z + η) :
    w ≤ D*z + (1+β)*η ∧ mixed β u p ≤ D*z + (1+β)*η := by
  have hb := h.room.le
  have hi := mul_le_mul_of_nonneg_right h.first hz
  unfold mixed
  constructor
  · linarith only [hi,hw,mul_nonneg hb (mul_nonneg (zero_le_one.trans h.fixed) hz),mul_nonneg hb hη]
  linarith only [hi,hp,mul_le_mul_of_nonneg_left hu hb]

end Reserve

namespace Reserve

variable {w w' u u' p p' : ℝ}
    (h : Reserve q M a L D ε β δ)

include h

theorem step (hw : 0 ≤ w) (hu : 0 ≤ u) (hp : 0 ≤ p) (hη : 0 ≤ η)
    (hw' : w' ≤ M*(u+p) + δ*w + η)
    (hu' : u' ≤ M*p + δ*w + η)
    (hp' : p' ≤ q*p + δ*w + η) :
    w' ≤ D*mixed β u p + ε*w + (1+β)*η ∧
    mixed β u' p' ≤ a.q*mixed β u p + ε*w + (1+β)*η := by
  have hb := h.room.le
  have hi := mul_le_mul_of_nonneg_right h.first hp
  have hm := mul_le_mul_of_nonneg_right h.margin hw
  unfold mixed
  constructor
  · linarith only [hi,hm,mul_le_mul_of_nonneg_right h.inner hu,hw',
      mul_nonneg hb (mul_nonneg (zero_le_one.trans h.fixed) hp),mul_nonneg hb hη,
      mul_nonneg hb (mul_nonneg h.small.le hw)]
  linarith only [mul_le_mul_of_nonneg_right h.next hp,hm,hp',
    mul_le_mul_of_nonneg_left hu' hb,mul_nonneg a.positive.le (mul_nonneg hb hu)]

theorem control (hη : 0 ≤ η) (hz : 0 ≤ z)
    (w u p : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, 0 ≤ u j) (hp : ∀ j, 0 ≤ p j)
    (ho : w 0 ≤ M*z + η ∧ u 0 ≤ M*z + η ∧ p 0 ≤ M*z + η)
    (hi : ∀ j < n, w (j+1) ≤ M*(u j+p j) + δ*w j + η ∧
      u (j+1) ≤ M*p j + δ*w j + η ∧ p (j+1) ≤ q*p j + δ*w j + η) :
    Control a.q D ε ((1+β)*η) z n w (fun j => mixed β (u j) (p j)) := by
  have hh := h.open_cost hz hη ho.1 ho.2.1 ho.2.2
  have ha (j) (hj : j < n) := h.step (hw j) (hu j) (hp j) hη
    (hi _ hj).1 (hi _ hj).2.1 (hi _ hj).2.2
  exact ⟨hw,fun j => add_nonneg (hp j) (mul_nonneg h.room.le (hu j)),hh.1,hh.2,
    fun j hj => (ha j hj).1,fun j hj => (ha j hj).2⟩

end Reserve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
