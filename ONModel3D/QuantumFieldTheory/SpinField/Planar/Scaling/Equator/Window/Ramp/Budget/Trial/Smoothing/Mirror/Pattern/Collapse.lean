module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Collapse.Cost

/-! Restore all active signs. We allow arbitrary further identifications
of like-coloured labels at every stage, so that a new equality of signs
only changes a representative map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

variable {V : Type} [DecidableEq V] [Fintype V]
    {S K L : Finset V} {F X D : Test V} {c i : V} {A : ℝ}

def route (f g : V → V) (F : Test V) : Test V := fun u v => F (u ∘ f) (v ∘ g)

def Holds (S : Finset V) (c : V) (D X : Test V) (A : ℝ) : Prop :=
  ∀ (f g : V → V), (∀ j ∈ S, f j ∈ S) → (∀ j ∈ S, g j ∈ S) →
    ∀ p : Bool, |score (route f g D) (mode c p)| ≤ A * weight (route f g X)

def Pays (S : Finset V) (c : V) (D X : Test V) (A : ℝ) (K L : Finset V) : Prop :=
  ∀ (f g : V → V), (∀ j ∈ S, f j ∈ S) → (∀ j ∈ S, g j ∈ S) →
    ∀ F, Reads (insert c K) (insert c L) F → Symmetric F →
      |score (route f g D) F| ≤ A * mean F * weight (route f g X)

theorem Holds.start (h : Holds S c D X A) : Pays S c D X (4*A) ∅ ∅ := by
  intro f g hf hg F hr he
  refine (anchor_score (by simpa using hr : Reads {c} {c} F) he (h f g hf hg)).trans_eq ?_
  ring

theorem Pays.transpose (h : Pays S c D X A K L) :
    Pays S c (exchange D) (exchange X) A L K := by
  intro f g hf hg F hr he
  have hs : Reads (insert c K) (insert c L) (exchange F) :=
    fun _ _ _ _ h₁ h₂ => hr _ _ _ _ h₂ h₁
  have hm : Symmetric (exchange F) := fun u v => he v u
  change |score (Pattern.exchange (route g f D)) F| ≤
    A * mean F * weight (Pattern.exchange (route g f X))
  rw [weight_exchange]
  simpa only [← score_exchange (route g f D) (Pattern.exchange F),exchange_exchange,
    mean_exchange] using h g f hg hf _ hs hm


def combine (c i : V) (f : V → V) : V → V := fun j => if f j = i then c else f j

omit [Fintype V] in
theorem tie_route (c i : V) (f g : V → V) (F : Test V) :
    tie c i true (route f g F) = route (combine c i f) g F := by
  funext u v
  refine congrArg (fun a => F a (v ∘ g)) ?_
  funext j
  by_cases h : f j = i <;> simp [Function.comp,combine,put,h]

theorem Pays.insert_left (h : Pays S c D X A K L) (hc : c ∈ S)
    (hA : 0 ≤ A) (hX : ∀ u v, 0 ≤ X u v) (i : V) :
    Pays S c D X (4*A) (insert i K) L := by
  intro f g hf hg F hr he
  have h₀ : ∀ u v, 0 ≤ route f g X u v := fun _ _ => hX _ _
  by_cases hi : i = c
  · subst i
    rw [Finset.insert_idem] at hr
    exact (h f g hf hg F hr he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) (mean_nonneg _)) (weight_nonneg h₀))
  have h' : ∀ j ∈ S, combine c i f j ∈ S := by
    intro j hj
    unfold combine
    split
    · exact hc
    · exact hf j hj
  refine score_le hi hA h₀ (h f g hf hg _ (tie_reads hr false) (tie_symmetric he c i false)) ?_
  intro s
  rw [tie_route,tie_route]
  exact h _ g h' hg _ (tie_reads hr s) (tie_symmetric he c i s)

theorem Pays.insert_right (h : Pays S c D X A K L) (hc : c ∈ S)
    (hA : 0 ≤ A) (hX : ∀ u v, 0 ≤ X u v) (i : V) :
    Pays S c D X (4*A) K (insert i L) :=
  (h.transpose.insert_left hc hA (fun u v => hX v u) i).transpose


theorem Holds.restore (h : Holds S c D X A) (hc : c ∈ S)
    (hA : 0 ≤ A) (hX : ∀ u v, 0 ≤ X u v) (K L : Finset V) :
    Pays S c D X (4^(K.card+L.card+1)*A) K L := by
  induction K using Finset.induction_on with
  | empty =>
    induction L using Finset.induction_on with
    | empty => simpa using h.start
    | @insert i L hi ih =>
      rw [Finset.card_insert_of_notMem hi,Finset.card_empty,zero_add,pow_succ',mul_assoc]
      simpa only [Finset.card_empty,zero_add] using ih.insert_right hc (by positivity) hX i
  | @insert i K hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.add_right_comm K.card 1 L.card,pow_succ',mul_assoc]
    exact ih.insert_left hc (by positivity) hX i

theorem Holds.bound (h : Holds S c D X A) (hc : c ∈ S)
    (hA : 0 ≤ A) (hX : ∀ u v, 0 ≤ X u v) (hr : Reads K L F) (he : Symmetric F) :
    |score D F| ≤ A * ((4:ℝ)^(K.card+L.card+1) * mean F * weight X) := by
  have hs : Reads (insert c K) (insert c L) F :=
    fun _ _ _ _ hu hv => hr _ _ _ _ (fun j hj => hu j (Finset.mem_insert_of_mem hj))
      (fun j hj => hv j (Finset.mem_insert_of_mem hj))
  refine (h.restore hc hA hX K L id id (fun _ hj => hj) (fun _ hj => hj) F hs he).trans_eq ?_
  change 4^(K.card+L.card+1)*A * mean F * weight X = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
