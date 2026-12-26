module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Stack
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Gain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Climb
import Mathlib.Tactic.Linarith

/-! First-slot bounds on dyadic cells imply the marked estimates on the windows of
all old slots. See positive/insert.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale width level dyadic decay)

variable {V R C : Type} [DecidableEq V] [Fintype R] [DecidableEq R] [Fintype C]
  [DecidableEq C] {K J ℓ : ℕ} {Λ : Scale V} {Y : Option (Set V) → Matrix R C ℝ}

/-- All restrictions on the first row slot are taken on the same matrix. -/
def MarkedRows (Y : Option (Set V) → Matrix R C ℝ) : Prop :=
  ∃ p : R → Entry V, ∀ I, Y I = Schatten.rows (fun a => Marked I (p a).2) (Y none)

omit [Fintype C] [DecidableEq C] in
theorem marked_cellRows (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (j : ℕ)
    (F : Entry V → C → ℝ) : MarkedRows fun I => cellRows site m J Λ I j F := by
  refine ⟨Report.table,fun I => ?_⟩
  ext a c
  have h : Marked none a.2.1 := trivial
  by_cases h₁ : Marked I a.2.1 <;> by_cases h₂ : j < Report.final a <;>
    simp [Schatten.rows,cellRows,Report.table,labelWeight,h₁,h₂,h]

omit [Fintype C] [DecidableEq C] in
theorem marked_pulse (site : Fin K → V) (m J : ℕ) (Λ : Scale V)
    (F : Fin K → Entry V → C → ℝ) : MarkedRows fun I => pulse site m J Λ I F := by
  refine ⟨fun a => Report.table a.2,fun I => ?_⟩
  ext ⟨j,a⟩ c
  have h : Marked none a.2.1 := trivial
  by_cases h₁ : Marked I a.2.1 <;> by_cases h₂ : j.val < Report.final a <;>
    simp [pulse,pile,Schatten.rows,cellRows,Report.table,labelWeight,h₁,h₂,h]

omit [DecidableEq V] in
theorem MarkedRows.cover (h : MarkedRows Y) {B I I' : Set V} (hb : B ⊆ I ∪ I') :
    norm 4 (Y (some B)) ≤ norm 4 (Y (some I)) + norm 4 (Y (some I')) := by
  obtain ⟨p,hp⟩ := h
  let Q (t : Bool) (a : R) := Marked (some (if t then I else I')) (p a).2
  have h₁ := norm_rows_cover (M := Y none) (P := fun a => Marked (some B) (p a).2)
    (Q := Q) fun a ha => by
      obtain ⟨hr,hx⟩ := ha
      rcases hb hx with h₂ | h₂
      · exact .inl ⟨true,hr,h₂⟩
      · exact .inl ⟨false,hr,h₂⟩
  rw [Fintype.sum_bool] at h₁
  rw [hp (some B),hp (some I),hp (some I')]
  exact h₁

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem MarkedRows.zero (h : MarkedRows Y) {B : Set V} (he : ∀ x, x ∉ B) : Y (some B) = 0 := by
  obtain ⟨p,hp⟩ := h
  rw [hp]
  ext a b
  have hn : ¬ Marked (some B) (p a).2 := fun ⟨_,hx⟩ => he _ hx
  simp [Schatten.rows,hn]

/-- The height cells used in all dyadic estimates. -/
def zone (Λ : Scale V) (k c : ℕ) : Set V := {x | dyadic Λ.T k (Λ.height x) = c}

omit [DecidableEq V] in
theorem band_cover {w k t : ℕ} (hw : w * 2^k ≤ Λ.T+1) (hw0 : 0 < w) :
    band Λ w t ⊆ zone Λ k (dyadic Λ.T k ((t-1)*w)) ∪
      zone Λ k (dyadic Λ.T k ((t-1)*w) + 1) := by
  intro x hx
  have he : t - 1 = Λ.height x / w := by rw [← show Λ.height x / w + 1 = t from hx, Nat.add_sub_cancel]
  rw [he]
  exact Insert.dyadic_window hw hw0

omit [DecidableEq V] in
theorem MarkedRows.bands (hm : MarkedRows Y) (hr : RankPlan Λ J ℓ) {θ η e : ℝ}
    (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ) (h₀ : norm 4 (Y none) ≤ η)
    (h : ∀ k, 2^k ≤ Λ.T+1 → ∀ c < 2^k, norm 4 (Y (some (zone Λ k c))) ≤ η * (((1:ℝ)/2)^k)^θ) :
    Bands Λ ℓ Y (2 * 4^θ * η) e := by
  have hη := (norm_nonneg _ _).trans h₀
  have h₁ : (1:ℝ) ≤ 4^θ := Real.one_le_rpow (by norm_num) hθ
  refine ⟨h₀.trans (le_mul_of_one_le_left hη (by linarith)),fun i hi t _ => ?_⟩
  have h₂ := Nat.mul_pos (rankBase_pos Λ) (by positivity : 0 < 2^i)
  let w := width Λ (rankBase Λ * 2^i)
  let k := level Λ.T w
  have hw : 0 < w := Insert.width_pos Λ hr.height h₂
  have hk : w * 2^k ≤ Λ.T+1 := Insert.level_le (Insert.width_le Λ h₂) hw
  have h₃ (c : ℕ) : norm 4 (Y (some (zone Λ k c))) ≤ η * (((1:ℝ)/2)^k)^θ := by
    by_cases hc : c < 2^k
    · exact h k ((Nat.le_mul_of_pos_left _ hw).trans hk) c hc
    · have h₄ : ∀ x, x ∉ zone Λ k c := fun x hx => hc (hx ▸ Insert.dyadic_lt (Λ.height_le x))
      rw [hm.zero h₄,Schatten.norm_zero (by norm_num)]
      positivity
  have h₄ := mul_le_mul_of_nonneg_left (Insert.cell_decay h₂ (hr.scale i hi) hθ he) hη
  refine (hm.cover (band_cover (t := t) hk hw)).trans ((add_le_add (h₃ _) (h₃ _)).trans ?_)
  unfold k w
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
