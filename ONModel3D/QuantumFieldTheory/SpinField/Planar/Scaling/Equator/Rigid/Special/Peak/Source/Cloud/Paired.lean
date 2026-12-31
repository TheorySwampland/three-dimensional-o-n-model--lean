module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Packet
import Mathlib.GroupTheory.Perm.Fin

/-! Only the scalar legs need to be counted. A magnetic point
from the source does not raise that count. Move the scalar legs
to the front before using a physical transformation formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table fields)
open Stress.Fixed (Observable)
open Critical

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) {d : ℝ} {g : Point 2 → Point 2} {k : Point 2 → ℝ}

def Acts (d : ℝ) (g : Point 2 → Point 2) (k : Point 2 → ℝ) (v : Fin m → Symbol) : Prop :=
  ∀ {z : Config 2 m}, Function.Injective z → (∀ i, 0 < k (z i)) →
    A.H _ v z = scales d k v z * A.H _ v (g ∘ z)

def rank (v : Fin m → Symbol) := (Finset.univ.filter fun i => v i = none).card

def Paired (d : ℝ) (g : Point 2 → Point 2) (k : Point 2 → ℝ) : Prop :=
  ∀ {m : ℕ} (v : Fin m → Symbol), rank v ≤ 2 → Acts A d g k v

theorem spin_of_zero {v : Fin m → Symbol} (h : rank v = 0) :
    ∃ l : Fin m → Fin 2, v = some ∘ l := by
  refine ⟨fun i => (v i).getD 0, ?_⟩
  funext i
  cases he : v i with
  | none =>
    have hp : 0 < rank v :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    exact (hp.ne' h).elim
  | some j => simp [he]

theorem move_none {v : Fin (m+1) → Symbol} (h : 0 < rank v) :
    ∃ (p : Equiv.Perm (Fin (m+1))) (w : Fin m → Symbol),
      v ∘ p = Fin.cons none w ∧ rank v = 1 + rank w := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h
  let p := Equiv.swap (0 : Fin (m+1)) j
  have he : (v ∘ p) 0 = none := by simp [p,(Finset.mem_filter.mp hj).2]
  let w : Fin m → Symbol := Fin.tail (v ∘ p)
  have hw : v ∘ p = Fin.cons none w := by
    simpa only [he] using (Fin.cons_self_tail (v ∘ p)).symm
  refine ⟨p,w,hw,?_⟩
  have hc : rank (v ∘ p) = rank v := by
    simp only [rank, Finset.card_filter]
    exact Equiv.sum_comp p (fun i => if v i = none then 1 else (0:ℕ))
  rw [← hc,hw]
  simp [rank, Finset.card_filter, Fin.sum_univ_succ, -Finset.sum_boole]

variable (ht : Tendsto t u atTop) (hg : InjOn g {x | 0 < k x})

include ht hg

theorem unpermute {v : Fin m → Symbol} (p : Equiv.Perm (Fin m))
    (h : Acts A d g k (v ∘ p)) : Acts A d g k v := by
  intro z hz hk
  have hi : Function.Injective (g ∘ z) := fun i j he => hz (hg (hk i) (hk j) he)
  have hs : scales d k (v ∘ p) (z ∘ p) = scales d k v z :=
    Equiv.prod_comp p (fun i => k (z i) ^ dimension d (v i))
  rw [← A.permute ht v hz p, ← A.permute ht v hi p, ← hs]
  exact h (hz.comp p.injective) (fun i => hk _)

theorem paired
    (h₀ : ∀ {m : ℕ} (l : Fin m → Fin 2), Acts A d g k (some ∘ l))
    (h₁ : ∀ {m : ℕ} (l : Fin m → Fin 2), Acts A d g k (fields l))
    (h₂ : ∀ {m : ℕ} (l : Fin m → Fin 2), Acts A d g k (Fin.cons none (fields l))) :
    Paired A d g k := by
  intro m v hv
  by_cases he : rank v = 0
  · obtain ⟨l,rfl⟩ := spin_of_zero he
    exact h₀ l
  cases m with
  | zero => simp [rank] at he
  | succ n =>
    obtain ⟨p,w,hp,hw⟩ := move_none (Nat.pos_of_ne_zero he)
    refine unpermute A ht hg p ?_
    rw [hp]
    by_cases hz : rank w = 0
    · obtain ⟨l,rfl⟩ := spin_of_zero hz
      exact h₁ l
    cases n with
    | zero => simp [rank] at hz
    | succ n =>
      obtain ⟨q,b,hq,hb⟩ := move_none (Nat.pos_of_ne_zero hz)
      obtain ⟨l,hl⟩ := spin_of_zero (show rank b = 0 by omega)
      let e := Equiv.Perm.decomposeFin.symm (0,q)
      have he' : (Fin.cons none w : Fin (n+2) → Symbol) ∘ e =
          Fin.cons none (fields l) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [e]
        | succ j =>
          have hj := congrFun hq j
          rw [hl] at hj
          simpa [e, fields] using hj
      refine unpermute A ht hg e ?_
      rw [he']
      exact h₂ l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
