module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Step

/-! The low and old tables restricted to the common stop. In the first contraction the old
table has observation rows. In the second product the old table is kept separate at each
observation. See positive/insert.md (4), (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Pick Old Full Level)

variable {V : Type} [Fintype V] [DecidableEq V] {K : ℕ} (site : Fin K → V) (m J : ℕ)
  (Λ : Scale V) (I I' : Option (Set V)) (τ : ℕ)

/-- The rows of a low coefficient up to the stop. -/
def low (d : ℕ) (F : Fin K → Pair.Form V) : Matrix (Fin K) (Fin d → Slot V K) ℝ :=
  Matrix.of fun j x => if j.val < τ then tagged site m j I (Pair.atom d (F j)) x else 0

/-- The old matrix at each step. -/
def pass (G : Fin K → Pair.Form V) (j : Fin K) :
    Matrix (Old (Slot V K) (J+1)) (Cell J K V) ℝ :=
  if j.val < τ then carried site m J Λ I I' j (G j) else 0

/-- The old matrices stacked over observation steps. -/
def observe (G : Fin K → Pair.Form V) :
    Matrix (Fin K × Old (Slot V K) (J+1)) (Cell J K V) ℝ :=
  Matrix.of fun p a => pass site m J Λ I I' τ G p.1 p.2 a

theorem pass_level {G : Fin K → Pair.Form V} (hG : ∀ j, Pair.Natural (G j)) :
    Level fun j => pass site m J Λ I I' τ G j := by
  intro j r z c a
  simp only [pass]
  split_ifs
  · exact carried_level site m J Λ I I' hG j r z c a
  · rfl

theorem observe_level {G : Fin K → Pair.Form V} (hG : ∀ j, Pair.Natural (G j)) :
    Level fun j y a => observe site m J Λ I I' τ G (j,y) a :=
  pass_level site m J Λ I I' τ hG

/-- The live step of a drift with an observed factor. -/
theorem block_single_step (d : ℕ) [NeZero d] {F G : Fin K → Pair.Form V}
    {j : Fin K} (hj : j.val < τ) (hF : Pair.Natural (F j)) (hG : Pair.Natural (G j)) :
    block site m J Λ I I' j (Pair.single d (F j) (G j)) = (out site m J d)ᵀ *
      ∑ t : Bool, singleStep Λ d t (low site m (tag I t) τ d F)
        (observe site m J Λ (tag I (!t)) I' τ G) j := by
  rw [block_single site m J Λ I I' j hF hG]
  congr 1
  exact sum_congr rfl fun t _ => by
    rw [singleStep_eq]
    have h₁ : low site m (tag I t) τ d F j =
        tagged site m j (tag I t) (Pair.atom d (F j)) := funext fun x => ite_eq_left hj
    have h₂ : (Matrix.of fun y c => observe site m J Λ (tag I (!t)) I' τ G (j,y) c) =
        carried site m J Λ (tag I (!t)) I' j (G j) := by
      change pass site m J Λ (tag I (!t)) I' τ G j = _
      exact ite_eq_left hj
    rw [h₁,h₂]

/-- The live step of a drift with two low factors. -/
theorem block_double_step (d : ℕ) [NeZero d] [NeZero (d+d)] {F G : Fin K → Pair.Form V}
    {j : Fin K} (hj : j.val < τ) (hF : Pair.Natural (F j)) (hG : Pair.Natural (G j)) :
    block site m J Λ I I' j (Pair.twin d (F j) (G j)) = (out site m J (d+d))ᵀ *
      ∑ t : Bool, ∑ S : Pick d d, doubleStep Λ d t S
        (low site m (tag (tag I t) (takes S)) τ d F)
        (low site m (tag (tag I t) (!takes S)) τ d F)
        (pass site m J Λ (tag I (!t)) I' τ G) j := by
  rw [block_twin site m J Λ I I' j hF hG]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  have h₁ := funext (tagged_twin site m j (tag I t) (Pair.atom d (F j)))
  rw [h₁,select_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [doubleStep_eq]
  simp only [low, pass, of_apply, hj, ite_true]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
