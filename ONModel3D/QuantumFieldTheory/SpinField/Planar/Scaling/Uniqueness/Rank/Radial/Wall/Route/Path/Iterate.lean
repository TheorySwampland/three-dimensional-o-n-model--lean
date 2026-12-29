module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Path.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Walk the prescribed finite path. At the next step retain a witness
from its old set of bonds or the actual bond just traversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal Thermal.Heat Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Real MeasureTheory
open scoped InnerProductSpace

variable {ν : Bond.State} {d D c C δ : ℝ} {p q : Site}


def Paid (ν : Bond.State) (p q : Site) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 →
    ∃ (E : Finset LatticeBond) (D : ℝ), 0 < D ∧ ∀ x y : Site, ∃ e ∈ E,
      mixedCov ν (link p q) (link x y) ≤ D * mixedCov ν (bondValue 2 e) (link x y) ^ (1-d)

def Local (ν : Bond.State) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∃ C : ℝ, 0 < C ∧ Step ν d C

theorem start (hν : IsFreeBoundaryState betaChi ν) (p : Site) : Paid ν p p := by
  refine fun _ _ _ => ⟨{(p,0)},1,zero_lt_one,fun x y => ⟨(p,0),Finset.mem_singleton_self _,?_⟩⟩
  rw [link_self,one_mul]
  exact rpow_nonneg (edge_nonneg hν _ _ _) _

theorem advance (hν : IsFreeBoundaryState betaChi ν) (h : Local ν)
    (hp : Paid ν p q) (e : LatticeBond) {r : Site}
    (he : q = e.1 ∧ r = target e ∨ q = target e ∧ r = e.1) :
    Paid ν p r := by
  intro δ hd hd'
  let a := √(1-δ)
  have ha : 0 < a := sqrt_pos.mpr (sub_pos.mpr hd')
  have heqa : a*a = 1-δ := mul_self_sqrt (sub_nonneg.mpr hd'.le)
  have ha' : a < 1 := by nlinarith only [heqa,hd]
  have heq : (1-(1-a)) = a := sub_sub_cancel _ _
  obtain ⟨E,D,hD,hp'⟩ := hp (1-a) (sub_pos.mpr ha') (sub_lt_self 1 ha)
  obtain ⟨C,hC,h₁⟩ := h (1-a) (sub_pos.mpr ha') (sub_lt_self 1 ha)
  refine ⟨insert e E,C*(D^a+2),by positivity,fun x y => ?_⟩
  obtain ⟨f,hf,hv⟩ := hp' x y
  have hi : mixedCov ν (link p r) (link x y) ≤ C *
      ((mixedCov ν (link p q) (link x y))^(1-(1-a)) +
        (mixedCov ν (bondValue 2 e) (link x y))^(1-(1-a))) := by
    rcases he with ⟨h₁',rfl⟩ | ⟨h₁',rfl⟩
    · exact (h₁ p q e x y (.inl h₁')).1 h₁'
    exact (h₁ p q e x y (.inr h₁')).2 h₁'
  rw [heq] at hv hi
  have hh := hi.trans (mul_le_mul_of_nonneg_left (pay (link_nonneg hν p q x y)
    (edge_nonneg hν f x y) (edge_nonneg hν e x y) ha ha'.le hD
    (edge_le ν f x y) (edge_le ν e x y) hv) hC.le)
  rw [← mul_assoc,heqa] at hh
  rcases le_total (mixedCov ν (bondValue 2 e) (link x y))
      (mixedCov ν (bondValue 2 f) (link x y)) with hle | hle
  · rw [max_eq_left hle] at hh
    exact ⟨f,Finset.mem_insert_of_mem hf,hh⟩
  rw [max_eq_right hle] at hh
  exact ⟨e,Finset.mem_insert_self ..,hh⟩

theorem walk (hν : IsFreeBoundaryState betaChi ν) (h : Local ν) (p q : Site) :
    Paid ν p q := by
  have move (r : Site) (hr : Paid ν p r) (i : Fin 3) (m : ℤ) :
      Paid ν p (r + m • Pi.single i (1:ℤ)) := by
    induction m using Int.induction_on with
    | zero => simpa using hr
    | succ m ih =>
      rw [add_smul,one_smul,← add_assoc]
      exact advance hν h ih (_,i) (Or.inl ⟨rfl,rfl⟩)
    | pred m ih =>
      rw [sub_smul,one_smul,← add_sub_assoc]
      refine advance hν h ih (_,i) (Or.inr ⟨?_,rfl⟩)
      exact (sub_add_cancel _ _).symm
  have carrier (A : Finset (Fin 3)) :
      Paid ν p (p + ∑ i ∈ A, (q i - p i) • Pi.single i (1:ℤ)) := by
    induction A using Finset.induction_on with
    | empty => simpa using start hν p
    | @insert i A hi ih =>
      rw [Finset.sum_insert hi,add_comm ((q i - p i) • _),← add_assoc]
      exact move _ ih _ _
  have he : (∑ i, (q i - p i) • Pi.single i (1:ℤ)) = q-p := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hu := carrier Finset.univ
  rw [he,add_comm p,sub_add_cancel] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
