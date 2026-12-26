module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition

/-! A sampled word retains one site per occurrence. Values outside
the list of supports do not enter the weighted sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

variable {I : Type} {L M : List (I →₀ ℝ)} {w : I →₀ ℝ} {i : I} {p q : List I}

theorem Picks.nil : Picks ([] : List (I →₀ ℝ)) [] := List.Forall₂.nil

theorem Picks.cons (hi : i ∈ w.support) (hp : Picks L p) : Picks (w :: L) (i :: p) :=
  List.Forall₂.cons hi hp

theorem picks_cons : Picks (w :: L) (i :: p) ↔ i ∈ w.support ∧ Picks L p :=
  List.forall₂_cons

theorem Picks.exists_cons (hp : Picks (w :: L) p) :
    ∃ i q, i ∈ w.support ∧ Picks L q ∧ p = i :: q :=
  List.forall₂_cons_left_iff.mp hp

theorem Picks.length_eq (hp : Picks L p) : p.length = L.length :=
  (List.Forall₂.length_eq hp).symm

theorem Picks.append (hp : Picks L p) (hq : Picks M q) : Picks (L ++ M) (p ++ q) := by
  induction hp with
  | nil => exact hq
  | cons hi _ ih => exact Picks.cons hi ih

theorem Picks.mem (hp : Picks L p) (hi : i ∈ p) : ∃ w ∈ L, i ∈ w.support := by
  induction hp with
  | nil => simp at hi
  | @cons w x L p hx _ ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨w, List.mem_cons_self, hx⟩
    obtain ⟨u, hu, hui⟩ := ih hi
    exact ⟨u, List.mem_cons_of_mem _ hu, hui⟩

theorem sum_atom (i : Site) (f : Site → ℝ) : sum (atom i) f = f i := by
  rw [sum, atom, Finsupp.support_single i one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_mul]

theorem sample_atom (i : Site) (L : List Replica.Free.Dose) (f : List Site → ℝ) :
    sample (atom i :: L) f = sample L (fun p => f (i :: p)) := by
  rw [sample, sum_atom]

theorem sample_congr {f g : List I → ℝ} (h : ∀ p, Picks L p → f p = g p) :
    sample L f = sample L g := by
  induction L generalizing f g with
  | nil => exact h [] Picks.nil
  | cons w L ih =>
    rw [sample, sample]
    exact Finset.sum_congr rfl fun i hi =>
      congrArg (w i * ·) (ih fun p hp => h (i :: p) (hp.cons hi))

theorem sample_const_mul (L : List (I →₀ ℝ)) (c : ℝ) (f : List I → ℝ) :
    sample L (fun p => c * f p) = c * sample L f := by
  induction L generalizing f with
  | nil => rfl
  | cons w L ih =>
    simp only [sample, sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ih (fun p => f (i :: p)), mul_left_comm]

theorem sample_mul (L : List (I →₀ ℝ)) (f : List I → ℝ) (c : ℝ) :
    sample L (fun p => f p * c) = sample L f * c := by
  simpa only [mul_comm c] using sample_const_mul L c f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
