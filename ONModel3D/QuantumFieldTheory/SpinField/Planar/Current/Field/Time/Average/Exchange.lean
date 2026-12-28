module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Choice
import Mathlib.Tactic.Positivity

/-! Exchange the excess double charge of an odd moment. The transferred
label is removed from the remaining list before it is charged as an end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average Component Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {m l : ℕ} {D : Finset Site} {P : Site → V} {n L X Y : List V}
    {f r M B K u : ℝ} {g : V → ℝ} {y : Site}

def Turn (D : Finset Site) (P : Site → V) (R : Rotor V E)
    (r : ℝ) (m : ℕ) (g : V → ℝ) (f K u : ℝ) : Prop :=
  ∀ (X : List Site) (Y n : List V), (∀ x ∈ X, x ∈ D) → X.length ≤ m →
    X.length = Y.length + 1 → n.length ≤ 1 →
    X.Pairwise (fun x z => r ≤ dist x z) →
    ∃ z X', (X.map P).Perm (z :: X') ∧
      value R (X.map P) Y [] n ≤ K/u *
        (f * (∑ i : ↥D, value R (X.map P) Y [] (P i :: n)) / D.card +
          g z * value R X' Y [z] n)

omit [DecidableEq V] in
theorem Turn.take (h : Turn D P R r m g f K u) (hl : Located D P r y L)
    (hm : L.length = m) (hp : L.Perm (X ++ Y)) (he : X.length = Y.length + 1)
    (hn : n.length ≤ 1) :
    Traded D P R (Located D P r y) (Apart D P r y) n g f K u L (value R X Y [] n) := by
  obtain ⟨A,B',rfl,rfl,hx,hs⟩ := hl.labels hp
  have ht := hp.length_eq
  rw [hm,List.length_append,List.length_map] at ht
  rw [List.length_map] at he
  obtain ⟨z,X',hz,hu⟩ := h A (B'.map P) n
    (fun _ h' => (hx _ (List.mem_append_left _ h')).1) (by omega) he hn
    (List.pairwise_append.mp hs).1
  have hp' : L.Perm (z :: (X' ++ B'.map P)) := hp.trans (hz.append_right _)
  have hg := Located.hereditary D P r y hl
    (show L.Perm ([z] ++ (X' ++ B'.map P)) from hp')
  refine ⟨_,_,⟨_,?_,le_rfl⟩,
    ⟨z,_,_,hp',hl.apart (hp'.mem_iff.mpr List.mem_cons_self),
      ⟨hg.2,X',B'.map P,[z],n,.refl _,List.perm_append_comm,rfl⟩,le_rfl⟩,hu⟩
  intro i
  exact ⟨hl,_,_,[],P i :: n,hp,List.perm_append_comm,rfl⟩

omit [DecidableEq V] [Fintype V] in
theorem Packed.spaced {T : List V → ℝ → Prop} {μ : Weight V →ₗ[ℝ] ℝ}
    (h : Packed D P m T B) (hK : 0 ≤ K)
    (hp : ∀ x : Fin m → ↥D, Located D P l y (marks P x) →
      ∃ c, T (marks P x) c ∧ μ (∏ i, time (P (x i))) ≤ K*c) :
    Average.spaced μ P D m l y ≤ K * B := by
  obtain ⟨v,hv,he,hs⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hK)
  rw [Average.spaced,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · rename_i hh
    obtain ⟨c,hc,hu⟩ := hp x (Located.marks_of hh.1 hh.2)
    exact hu.trans (mul_le_mul_of_nonneg_left (he _ _ hc) hK)
  exact mul_nonneg hK (hv _)

theorem Turn.site (h : Turn D P R l m g f K u) (hm : Odd m)
    (ht : Packed D P m (Traded D P R (Located D P l y) (Apart D P l y) [P y] g f K u) B) :
    spaced (Mark.fromSite R (P y)) P D m l y ≤ (m.factorial : ℝ) * B := by
  refine ht.spaced (Nat.cast_nonneg _) ?_
  intro x hx
  obtain ⟨X,Y,hp,he,hs⟩ := Mark.site_odd R (P y) hm (fun i => P (x i))
  exact ⟨_,h.take hx (marks_length ..) hp he (by simp),hs⟩

theorem Turn.field (h : Turn D P R l m g f K u) (hm : Odd m)
    (ht : Packed D P m (Traded D P R (Located D P l y) (Apart D P l y) [] g f K u) B) :
    spaced (expectation R) P D m l y ≤ 2 * (m.factorial : ℝ) * B := by
  refine ht.spaced (by positivity) ?_
  intro x hx
  obtain ⟨X,Y,hp,he,hs⟩ := Mark.field_odd R hm (fun i => P (x i))
  exact ⟨_,h.take hx (marks_length ..) hp he (by simp),hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
