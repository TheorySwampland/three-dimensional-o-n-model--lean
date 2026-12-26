module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Mark
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Cross

/-! A single or double insertion on the live pair of endpoint spaces. The old rows already
carry the column endpoint mask, and the row transfer is independent of the report time.
See positive/insert.md (4), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Pick Old Full Level)

variable {V : Type} [Fintype V] [DecidableEq V] {K d : ℕ} (site : Fin K → V) (m : ℕ)
  (J : ℕ) (Λ : Scale V) (I I' : Option (Set V))

/-- The weight of a column of the pair at a step. -/
def column (j : Fin K) (a : Cell J K V) : ℝ :=
  if j.val < Report.final a then labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I a else 0

/-- The pair at a step with the row and column weights and the endpoint masks. -/
def block (j : Fin K) (F : Entry V → Entry V → ℝ) : Matrix (Cell J K V) (Cell J K V) ℝ :=
  raise Report.final (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I)
    (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I') Report.table j F

/-- The old table with separate row endpoints. -/
def carried (j : Fin K) (G : Pair.Form V) :
    Matrix (Old (Slot V K) (J+1)) (Cell J K V) ℝ :=
  transfer site m J Fin.val * block site m J Λ I I' j (Pair.value G)

/-- The transpose returning the inserted rows has this contraction as its adjoint. -/
def out (d : ℕ) : Matrix (Full (Slot V K) d (J+1)) (Cell J K V) ℝ :=
  transfer site m J fun i : Fin (J+1) => d+i.val

theorem top_out (d : ℕ) : top (out site m J d) ≤ 1 :=
  top_transfer site m (fun _ _ h => Fin.ext (Nat.add_left_cancel h))

theorem top_old : top (transfer site m J (Fin.val : Fin (J+1) → ℕ)) ≤ 1 :=
  top_transfer site m Fin.val_injective

omit [Fintype V] in
theorem block_eq (j : Fin K) (F : Entry V → Entry V → ℝ) :
    block site m J Λ I I' j F = cellRows site m J Λ I j
      (fun x a => column site m J Λ I' j a * F x (Report.table a)) := by
  ext a b
  simp only [block, raise, of_apply, cellRows, column]
  by_cases h : j.val < Report.final a <;> by_cases h' : j.val < Report.final b <;> simp [h,h',mul_assoc]

theorem carried_eq (j : Fin K) (G : Pair.Form V) :
    carried site m J Λ I I' j G =
      rows site m (Fin.val : Fin (J+1) → ℕ) Λ I j
        (fun x a => column site m J Λ I' j a * Pair.value G x (Report.table a)) := by
  rw [carried, block_eq, rows_old]

theorem norm_carried (j : Fin K) (G : Pair.Form V) :
    norm 4 (carried site m J Λ I I' j G) ≤ norm 4 (block site m J Λ I I' j (Pair.value G)) := by
  refine (norm_mul_le_top (by norm_num) _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg 4 _) (top_old _ _ _)

/-- With the first slot set aside, the old rows are symmetric in the other slots. -/
theorem carried_level {G : Fin K → Pair.Form V} (hG : ∀ j, Pair.Natural (G j)) :
    Level (fun j y a => carried site m J Λ I I' j (G j) y a) := by
  intro j r z c a
  let π := Equiv.swap (Insert.target c) c
  have h1 : sites (z ∘ π) = sites z ∘ π := rfl
  have h2 : Marked I (sites (z ∘ π)) ↔ Marked I (sites z) := by
    rcases I with _ | I
    · exact Iff.rfl
    ·
      change (∃ h, sites (z ∘ π) ⟨0,h⟩ ∈ I) ↔ ∃ h, sites z ⟨0,h⟩ ∈ I
      simp only [h1, Function.comp_apply, π, Insert.swap_target_zero]
  have h3 : (label (z ∘ π)).1 = ⟨r.val,sites z ∘ π⟩ := rfl
  have h4 : (label z).1 = ⟨r.val,sites z⟩ := rfl
  change carried site m J Λ I I' j (G j) ⟨r,z ∘ π⟩ a = carried site m J Λ I I' j (G j) ⟨r,z⟩ a
  rw [carried_eq]
  simp only [rows, of_apply, h3, h4, liveWeight_perm, (hG j).perm, h1, scale_perm]
  by_cases h : Marked I (sites z) <;> simp [h, h2]

/-- One homogeneous insertion into an already marked pair. -/
theorem block_single (j : Fin K) [NeZero d] {F G : Pair.Form V} (hF : Pair.Natural F)
    (hG : Pair.Natural G) :
    block site m J Λ I I' j (Pair.single d F G) = (out site m J d)ᵀ *
      ∑ t : Bool, select Λ d t (tagged site m j (tag I t) (Pair.atom d F))
        (carried site m J Λ (tag I (!t)) I' j G) := by
  simp only [carried, block_eq]
  exact cell_select site m J Λ I j (adds_single hF hG d Report.table (column site m J Λ I' j))

/-- Two insertions on the same side of the marked pair. -/
theorem block_twin (j : Fin K) [NeZero (d+d)] {F G : Pair.Form V} (hF : Pair.Natural F)
    (hG : Pair.Natural G) :
    block site m J Λ I I' j (Pair.twin d F G) = (out site m J (d+d))ᵀ *
      ∑ t : Bool, select Λ (d+d) t (tagged site m j (tag I t) (fun x : Fin (d+d) → V =>
        ∑ S : Pick d d, Pair.atom d F (S.split x).1 * Pair.atom d F (S.split x).2))
        (carried site m J Λ (tag I (!t)) I' j G) := by
  simp only [carried, block_eq]
  exact cell_select site m J Λ I j (adds_twin hF hG d Report.table (column site m J Λ I' j))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
