module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Jet

/-! Mixed means and coefficients commute with a relabelling of the slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {Ω V I J : Type} [DecidableEq J] [DecidableEq I]

theorem corrected_map [Fintype I] [Fintype J] (E : (Ω → ℝ) → ℝ)
    (V Q : J → Ω → ℝ) (e : I ≃ J) :
    Tensor.corrected (Tensor.cumulant E (V ∘ e)) (Q ∘ e) =
      Tensor.corrected (Tensor.cumulant E V) Q := by
  ext ω
  rw [corrected_eq,corrected_eq,← map_univ_equiv e]
  refine .trans ?_ (congrArg (fun F : Series I ℝ => F univ) (pull_wick e.toEmbedding _ _)).symm
  exact wick_congr _ fun A _ n => (cumulant_map E e.toEmbedding V n).symm

theorem shifted_equiv [Fintype I] [Fintype J] (E : (Ω → ℝ) → ℝ)
    (Q : V → Ω → ℝ) (u : V → ℝ) (e : I ≃ J) (x : J → V) :
    shifted E Q u (x ∘ e) = shifted E Q u x :=
  corrected_map E (fun a => Q (x a)) (fun a σ => Q (x a) σ - u (x a)) e

/-- The exceptional slots of a subtable under an arbitrary indexing. -/
def sub {b : ℕ} {A : Finset J} (T : Finset J) (e : Fin b ≃ ↥A) : Finset (Fin b) :=
  univ.filter fun i => (e i).val ∈ T

variable {A T : Finset J} {b : ℕ}

@[simp] theorem mem_sub {e : Fin b ≃ ↥A} {i : Fin b} :
    i ∈ sub T e ↔ (e i).val ∈ T := by simp [sub]

theorem card_sub (T : Finset J) (e : Fin b ≃ ↥A) : #(sub T e) = #(A ∩ T) := by
  refine card_bij (fun i _ => (e i).val)
    (fun i hi => mem_inter.mpr ⟨(e i).property,mem_sub.mp hi⟩)
    (fun i _ j _ h => e.injective (Subtype.ext h)) (fun i hi => ?_)
  have h := mem_inter.mp hi
  exact ⟨e.symm ⟨i,h.1⟩,mem_sub.mpr (by simpa using h.2),by simp⟩

theorem sub_empty (h : Disjoint A T) (e : Fin b ≃ ↥A) : sub T e = ∅ :=
  card_eq_zero.mp (by rw [card_sub,disjoint_iff_inter_eq_empty.mp h,card_empty])

variable (E₀ E F : (Ω → ℝ) → ℝ) (Q U : Site → Ω → ℝ)

def assigned (U : Site → Ω → ℝ) (T : Finset J) (a : J) (x : Site) : Ω → ℝ :=
  if a ∈ T then 0 else U x

def raw : Family J Site := tuned E₀ (fun _ => Q) (fun _ x => E (Q x))

def mixed (T : Finset J) : Family J Site :=
  tuned E₀ (fun i x => Q x - assigned U T i x) (fun i x => E (assigned U T i x))

theorem jet_mixed (e : Fin b ≃ ↥A) (x : ↥A → Site) :
    jet F Q (mixed E₀ E Q U T) A x = F (mixedTable E₀ E Q U (sub T e) (x ∘ e)) := by
  rw [mixed,jet_tuned]
  refine congrArg F ?_
  rw [← corrected_map E₀ _ _ e]
  simp only [mixedTable,Function.comp_def,assigned,mem_sub]

theorem jet_raw (A : Finset J) (x : ↥A → Site) :
    jet F Q (raw E₀ E Q) A x = F (shifted E₀ Q (fun a => E (Q a)) x) :=
  jet_tuned _ _ _ _ _ _ _

/-- The exponent from the mixed to the unprojected table. -/
def change (T : Finset J) : Family J Site :=
  (mixed E₀ E Q U T).add (raw E₀ E Q).neg

theorem change_eq (hb : 1 ≤ b) (e : Fin b ≃ ↥A) (x : ↥A → Site) :
    change E₀ E Q U T A x = correction E₀ E Q U (sub T e) (x ∘ e) := by
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have he : #A = b := by simpa using Fintype.card_congr e.symm
  have h₁ (f : ↥A → Ω → ℝ) : Tensor.cumulant E₀ f univ = Tensor.cumulant E₀ (f ∘ e) univ := by
    rw [← map_univ_equiv e]
    exact cumulant_map E₀ e.toEmbedding f univ_nonempty
  rw [change,Family.add,Family.neg,mixed,raw,tuned,tuned,he,h₁,h₁ (fun a : ↥A => Q (x a))]
  simp only [correction,Tensor.joint,Function.comp_def,assigned,mem_sub]
  split
  · rw [← e.prod_comp (fun i : ↥A => E (if i.val ∈ T then 0 else U (x i))),
      ← e.prod_comp (fun i : ↥A => E (Q (x i)))]
    ring
  · ring

theorem correction_symm (hb : 1 ≤ b) :
    Table.Symmetric.IsSymmetric (fun x : Fin b → Site => correction E₀ E Q U ∅ x) := by
  intro π x
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have h : Tensor.cumulant E₀ (fun a => Q (x (π a)) - U (x (π a))) univ =
      Tensor.cumulant E₀ (fun a => Q (x a) - U (x a)) univ :=
    joint_equiv E₀ (fun y => Q y - U y) π x
  have h' : Tensor.joint E₀ Q (fun i => x (π i)) = Tensor.joint E₀ Q x := joint_equiv E₀ Q π x
  simp [correction,h,h',Equiv.prod_comp π (fun a => E (U (x a))),Equiv.prod_comp π (fun a => E (Q (x a)))]

def space (A : ℝ) (R r : ℕ) (p : ℤ) (T : Finset J) (i : J) : Finset Site :=
  zone A R r p (i ∈ T)

theorem amount_area {a : ℝ} {R r : ℕ} {p : ℤ} (e : Fin b ≃ ↥A)
    {K : Family J Site} {f : (Fin b → Site) → ℝ}
    (he : ∀ x : ↥A → Site, K A x = f (x ∘ e)) :
    amount (space a R r p T) K A = area a R r p (sub T e) f :=
  rect_equiv e (fun i => by simp only [space,mem_sub]) he

theorem ordinary_change [Fintype J] {W : Finset Site} (hb : 1 ≤ b) :
    Copies Tᶜ (change E₀ E Q U T)
      (fun x : Fin b → ↥W => correction E₀ E Q U ∅ fun a => (x a).val) := by
  intro B hB _ x e
  have hbt : Disjoint B T := disjoint_left.mpr fun a ha ht => mem_compl.mp (hB ha) ht
  rw [change_eq E₀ E Q U hb e,sub_empty hbt]
  rfl

theorem area_square (a : ℝ) (R r b : ℕ) (p : ℤ) (F : (Fin b → Site) → ℝ) :
    area a R r p ∅ F = Tensor.square (fun x : Fin b → ↥(zone a R r p False) =>
      F fun i => (x i).val) := by
  have h : (fun i : Fin b => zone a R r p (i ∈ (∅ : Finset (Fin b)))) =
      fun _ => zone a R r p False := by simp
  rw [area,h]
  exact rect_const _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
