module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Term

/-! Inserting a homogeneous left factor in the finer rows. A label on the original table is
imposed after insertion. The transpose of the lift then recovers the matrix on the endpoint
space. See positive/insert.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Finset Matrix Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Pick Old Full Split insertion)

variable {V C : Type} [Fintype V] [DecidableEq V] {K J n d : ℕ} (site : Fin K → V) (m : ℕ)

/-- A homogeneous term of order `d` added to the rows `G`. -/
def Adds (U : (Fin d → V) → ℝ) (G F : Entry V → C → ℝ) : Prop :=
  (∀ a, a.1 < d → ∀ c, F a c = 0) ∧
    ∀ k (x : Fin (d+k) → V) c, F ⟨d+k,x⟩ c =
      ∑ S : Pick d k, U (S.split x).1 * G ⟨k,(S.split x).2⟩ c

/-- A low kernel with the endpoints of its own slots. -/
def kernel (j : Fin K) (U : (Fin d → V) → ℝ) (x : Fin d → Slot V K) : ℝ :=
  liveWeight site m j x * U (sites x)

/-- The old rows with their own endpoints. -/
def old (J : ℕ) (Λ : Scale V) (j : Fin K) (G : Entry V → C → ℝ) : Matrix (Old (Slot V K) (J+1)) C ℝ :=
  rows site m Fin.val Λ none j G

/-- An insertion, with the order of the old slots in `Fin n`. -/
def put (Λ : Scale V) (U : (Fin d → Slot V K) → ℝ) (Y : Matrix (Old (Slot V K) n) C ℝ) :
    Matrix (Full (Slot V K) d n) C ℝ :=
  Matrix.of (insertion (fine K Λ) (fun _ _ => True) fun q a => U q.2.1 * Y ⟨q.1,q.2.2⟩ a)

open scoped Classical in
/-- Marking a row after insertion. -/
def marked (I : Option (Set V)) (Y : Matrix (Full (Slot V K) d n) C ℝ) :
    Matrix (Full (Slot V K) d n) C ℝ :=
  Matrix.of fun z a => if Marked I (sites z.2) then Y z a else 0

omit [Fintype V] [DecidableEq V] in
theorem adds_single {F G : Pair.Form V} (hF : Pair.Natural F) (hG : Pair.Natural G)
    (d : ℕ) (b : C → Entry V) (c : C → ℝ) :
    Adds (Pair.atom d F) (fun x a => c a * Pair.value G x (b a))
      (fun x a => c a * Pair.single d F G x (b a)) := by
  refine ⟨fun x hx a => ?_,fun k x a => ?_⟩ <;> dsimp only
  · rw [Pair.single_short _ _ _ _ hx, mul_zero]
  rw [Pair.single_eq hF hG, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] [DecidableEq V] in
theorem adds_twin {F G : Pair.Form V} (hF : Pair.Natural F) (hG : Pair.Natural G)
    (d : ℕ) (b : C → Entry V) (c : C → ℝ) :
    Adds (fun x : Fin (d+d) → V => ∑ S : Pick d d,
      Pair.atom d F (S.split x).1 * Pair.atom d F (S.split x).2)
      (fun x a => c a * Pair.value G x (b a)) (fun x a => c a * Pair.twin d F G x (b a)) := by
  refine ⟨fun x hx a => ?_,fun k x a => ?_⟩ <;> dsimp only
  · rw [Pair.twin_short _ _ _ _ hx, mul_zero]
  rw [Pair.twin_eq hF hG, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] in
theorem put_eq (J : ℕ) (Λ : Scale V) (I : Option (Set V)) (j : Fin K)
    {U : (Fin d → V) → ℝ} {G F : Entry V → C → ℝ} (h : Adds U G F) :
    marked I (put Λ (kernel site m j U) (old site m J Λ j G)) =
      rows site m (fun i : Fin (J+1) => d + i.val) Λ I j F := by
  ext z a
  rw [marked, of_apply, rows, of_apply]
  by_cases h1 : Marked I (sites z.2)
  · rw [ite_eq_left h1, ite_eq_left h1, put, of_apply, insertion]
    change _ = liveWeight site m j z.2 * scale Λ (sites z.2) * F ⟨d+z.1.val,sites z.2⟩ a
    rw [h.2, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [liveWeight_split site m j z.2 S, fine_split Λ z.2 S]
    have h4 : old site m J Λ j G ⟨z.1,(S.split z.2).2⟩ a =
        liveWeight site m j (S.split z.2).2 * scale Λ (sites (S.split z.2).2) *
          G ⟨z.1.val,sites (S.split z.2).2⟩ a :=
      ite_eq_left (show Marked none (sites (S.split z.2).2) from trivial)
    simp only [kernel, ite_true, h4]
    have h2 : (S.split (sites z.2)).1 = sites (S.split z.2).1 := rfl
    have h3 : (S.split (sites z.2)).2 = sites (S.split z.2).2 := rfl
    rw [h2, h3]
    ring
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- The exact formula including both endpoint transfers, valid for each fixed time. -/
theorem cell_insert (J : ℕ) (Λ : Scale V) (I : Option (Set V)) (j : Fin K)
    {U : (Fin d → V) → ℝ} {G F : Entry V → C → ℝ} (h : Adds U G F) :
    cellRows site m J Λ I j F =
      (transfer site m J (fun i : Fin (J+1) => d+i.val))ᵀ *
        marked I (put Λ (kernel site m j U)
          (transfer site m J (Fin.val : Fin (J+1) → ℕ) * cellRows site m J Λ none j G)) := by
  rw [← rows_old]
  exact ((congrArg ((transfer site m J (fun i : Fin (J+1) => d+i.val))ᵀ * ·)
    (put_eq site m J Λ I j h)).trans (rows_full site m J d Λ I j F h.1)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
