module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Layer
import Mathlib.Tactic.Linarith

/-! The central pair is read as one piece. Further out the two
opposite pieces use disjoint local boxes, with the first piece
retained in the condition of the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

namespace Read

open Tent Crown
variable {S : Finset Sweep.Site → ℝ} {x L d K M b α : ℝ} {j : ℕ}
    {f p : ℝ → ℝ}

variable {p₀ C : ℝ}

def Local (S : Finset Sweep.Site → ℝ) (K M α p₀ C : ℝ) : Prop :=
  ∀ {c : ℂ} {w L p : ℝ} {f : ℝ → ℝ} {A X : Set ℂ},
    p ∈ Ioc (0:ℝ) p₀ → Frame .affine (K+2*M+K) (Section.ratio K M) c w L f →
    Cut f A → Test (Section.ratio K M) p c w L f X →
      fee S (box c w (2*L)) X A ≤ C*p^α

theorem shell (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (hp : 2*M*scale d j/L ∈ Ioc (0:ℝ) (min p₀ (1/8))) (hc : 0 ≤ C)
    (ha : Local S K M α p₀ C) :
    fee S (frame f x d K M) (band f L d K M x j) (cut f L d M x j) ≤
      2*C*(2*M*scale d j/L)^α := by
  have hw := window_band f L d K M x j
  have hcut := measurable_cut f L d M x j
  by_cases hj : j = 0
  · have h₀ := Crown.price (j := j) hs he h hK hM hd hL (.inl (rfl : (1:ℝ) = 1))
      (hX := inter_subset_left) hw (fun _ hz => ⟨hz.2,.inl hj⟩) hp ha _ hcut
      (fun _ _ => Iff.rfl)
    exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith only [hc])
      (Real.rpow_nonneg hp.1.le _))

  let X := band f L d K M x j ∩ {z : ℂ | x ≤ z.re}
  let Y := band f L d K M x j ∩ {z : ℂ | z.re < x}
  let A := cut f L d M x j
  have heq : band f L d K M x j = X ∪ Y := by
    ext z
    simp only [X,Y,mem_union,mem_inter_iff,mem_ofPred_eq]
    grind
  have hxy : Disjoint X Y :=
    disjoint_left.mpr fun z hx hy => (show z.re < x from hy.2).not_ge hx.2
  have hx : Sweep.Window X := inside hw
    (isClosed_le continuous_const Complex.continuous_re).measurableSet
  have hy : Sweep.Window Y := inside hw
    (isOpen_lt Complex.continuous_re continuous_const).measurableSet
  have hg := (node_strict hd).monotone (show 1 ≤ j by omega)
  have hb : scale d j ≤ node d j := by
    have h1 : node d 1 = d/2 := by
      have hm := node_step d 0
      simpa only [node_zero,sub_zero,scale_zero] using hm
    rw [h1] at hg
    unfold node at hg ⊢
    linarith only [hg]
  have ht := scale_pos hd j
  have hright := Crown.price (j := j) hs he h hK hM hd hL (.inl (rfl : (1:ℝ) = 1))
    (X := X) (hX := fun _ hz => hz.1.1) hx (fun _ hz =>
      ⟨hz.1.2,.inr (by rw [one_mul]; exact sub_nonneg.mpr hz.2)⟩)
    hp ha (A \ Y) (hcut.diff hy.measurable)
  have hleft := Crown.price (j := j) hs he h hK hM hd hL (.inr (rfl : (-1:ℝ) = -1))
    (X := Y) (hX := fun _ hz => hz.1.1) hy (fun _ hz =>
      ⟨hz.1.2,.inr (by rw [neg_one_mul,neg_sub]; exact sub_nonneg.mpr hz.2.le)⟩)
    hp ha (A ∪ X) (hcut.union hx.measurable)

  have hxp : X ⊆ frame f x d K M := fun _ hz => hz.1.1.1
  have hyp : Y ⊆ frame f x d K M := fun _ hz => hz.1.1.1
  rw [heq,divide S hxp hyp hxy,two_mul C,add_mul]
  refine add_le_add (hright ?_) (hleft ?_)
  · intro z hz
    have hh : |z.re - Section.center x d j 1| < Section.width d j := hz.1
    simp only [Section.width,Section.center,ite_eq_right hj,one_mul] at hh
    exact (and_iff_left (show z ∉ Y from fun hu =>
      (show z.re < x from hu.2).not_ge
        (by linarith only [(abs_lt.mp hh).1,hb,ht]))).symm
  intro z hz
  have hh : |z.re - Section.center x d j (-1)| < Section.width d j := hz.1
  simp only [Section.width,Section.center,ite_eq_right hj,neg_one_mul] at hh
  exact (or_iff_left (show z ∉ X from fun hu =>
    (show x ≤ z.re from hu.2).not_gt
      (by linarith only [(abs_lt.mp hh).2,hb,ht]))).symm

end Read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
