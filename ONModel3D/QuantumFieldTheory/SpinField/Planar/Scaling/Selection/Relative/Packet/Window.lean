module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Window.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Localization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! A cubic cutoff in the original window absorbs the cost of all
input letters even at arbitrary depth. The power of the block volume
remains explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Window

open Reference Meet Meet.Reading Meet.Reading.Orbit Meet.Restart.Layer
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical


open Terminal MeasureTheory NonGaussian

private theorem radius_bound (n r : ℕ) : Tree.radius (n+r) r ≤ (n+1)+1 := by
  unfold Tree.radius
  refine Nat.succ_le_succ ((ceilDiv_le_iff_le_mul (width_pos r)).mpr ?_)
  rw [Nat.mul_comm,Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right n (width_pos r))
    (show r ≤ width r by unfold width; omega)

private theorem cutoff_bound (H n : ℕ) : cutoff H (n+1) ≤ cutoff (H * 2^3) n := by
  unfold cutoff
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left H (Nat.pow_le_pow_left (by omega) _)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem spatial (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
      {m : ℕ} {K : Channel (width m) A} {q : Letters A}
      (hc : Mixing.Interior K) (hk : K.push q = q) (hh : Homogeneous q) (e : Estimates hk),
      Restart.Tagged.Visits ν δ hc q →
      ∃ (H : ℕ) (s C : ℝ), 0 < s ∧ s < 1 ∧ 0 ≤ C ∧
      ∀ t n : ℕ, ∀ x : LocalTest.regular hk,
      (source hk).localize (cubes.box n) x.val = x.val → ∀ j, cutoff H n < j →
        ‖(source hk).slice cubes j ((advance hh e ^ t) x).val‖ ≤
          ((width m:ℝ)^3)^t * C * ((j+1:ℝ)*s^j) * ‖x.val‖ := by
  obtain ⟨δ,C,c,hδ,hC,he,hr⟩ := residual hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ m K q hc hk hh e hv
  obtain ⟨B,hB,hp⟩ := price hk
  obtain ⟨H,hH⟩ := pays B he
  refine ⟨H*2^3,Real.exp (-c/2),C,Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),
    hC.le,?_⟩
  intro t n x hx j hj
  have hj' := (cutoff_bound H n).trans_lt hj
  have hJ := hH.before hj'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  rw [Nat.add_comm 2] at hj' hJ ⊢
  refine (slice_bound hk (j+1) _).trans ?_
  change ‖((advance hh e ^ t) x).val -
    (source hk).localize (box j) ((advance hh e ^ t) x).val‖ ≤ _
  have hn : cubes.box n ⊆ box n := cubes.increase (Nat.le_succ n)
  let a := fun y => (source hk).average (cubes.box n) y x.val
  have ha : x.val = (Hilbert.tests q).expand (box n) (a ∘ Reading.project hn) := by
    rw [← (Hilbert.tests q).expand_refine hn]
    exact hx.symm.trans ((source hk).localize_apply _ _)
  cases t with
  | zero =>
    have hs : box n ⊆ box j := cubes.increase (Nat.succ_le_succ (by omega))
    have hu := (source hk).localize_expand hs (a ∘ Reading.project hn)
    rw [← ha] at hu
    rw [pow_zero,one_apply_eq_self,hu,sub_self,norm_zero]
    positivity
  | succ t =>
    let E := Real.exp (B*(((n+1:ℕ):ℝ)+1)^3)
    have ha' (y) : |(a ∘ Reading.project hn) y| ≤ E * ‖x.val‖ := by
      refine (hp _ _ y).trans ?_
      rw [← ha]
      unfold E
      push_cast
      gcongr
      linarith
    obtain ⟨d,hd,hu⟩ := expanded hh e t n x _ ha ha'
    have hm := radius_bound n (Tree.extent m t)
    have ht : Tree.radius (n+Tree.extent m t) (Tree.extent m t)+16 ≤ j →
        Tree.Visits ν q.toMeasure id (Tree.power (rule hc) t) j δ := by
      intro h
      have h₁ : 1 ≤ Tree.radius (n+Tree.extent m t) (Tree.extent m t) := Nat.succ_pos _
      exact hv t j (by omega)
    let D := ((width m:ℝ)^3)^(t+1)
    have hi := hr hc hk t _ j d (D * (E * ‖x.val‖)) (by unfold D E; positivity) hu
      (by omega) ht
    rw [hd]
    refine hi.trans ?_
    have h := hH.absorb he hC.le hm hj'
      (mul_nonneg (show 0 ≤ D by unfold D; positivity) (norm_nonneg x.val))
    unfold E D at *
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · ring
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Window
end
