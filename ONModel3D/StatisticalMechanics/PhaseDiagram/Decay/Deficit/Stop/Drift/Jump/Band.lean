module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Select
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Band

/-! Moving an old slot to the front and covering its window by two dyadic labels
preserve the eighth norm estimates used for the one-step charge. See onset/jump.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (width level dyadic decay EightOn)

variable {V R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  {K J ℓ : ℕ} {Λ : Scale V} {Y : Option (Set V) → Matrix R C ℝ}

theorem eight_part_le {τ : Type} [DecidableEq τ] (l : R → τ) (t : τ) (M : Matrix R C ℝ) :
    norm 8 (rowPart l t M) ≤ norm 8 M := by
  rw [← Schatten.norm_transpose (by norm_num),transpose_rowPart]
  exact (Insert.norm_part_le (by norm_num) l t Mᵀ).trans_eq (Schatten.norm_transpose (by norm_num) _)

theorem MarkedRows.cover_eight (h : MarkedRows Y) {B I I' : Set V} (hb : B ⊆ I ∪ I') :
    norm 8 (Y (some B)) ≤ norm 8 (Y (some I)) + norm 8 (Y (some I')) := by
  obtain ⟨p,hp⟩ := h
  let f (a : R) := decide (Marked (some B) (p a).2 ∧ Marked (some I) (p a).2)
  let g (a : R) := decide (Marked (some B) (p a).2 ∧ ¬Marked (some I) (p a).2)
  have he : Y (some B) = rowPart f true (Y (some I)) + rowPart g true (Y (some I')) := by
    ext a c
    have h₁ : Marked (some B) (p a).2 → ¬Marked (some I) (p a).2 → Marked (some I') (p a).2 := by
      rintro ⟨ha,hx⟩ hn
      exact ⟨ha,(hb hx).resolve_left fun h' => hn ⟨ha,h'⟩⟩
    rw [hp (some B),hp (some I),hp (some I')]
    by_cases h₂ : Marked (some B) (p a).2
    · by_cases h₃ : Marked (some I) (p a).2
      · simp [Schatten.rows,f,g,rowPart_apply,h₂,h₃]
      · simp [Schatten.rows,f,g,rowPart_apply,h₂,h₃,h₁ h₂ h₃]
    · simp [Schatten.rows,f,g,rowPart_apply,h₂]
  rw [he]
  exact (norm_add_le (by norm_num) _ _).trans (add_le_add (eight_part_le _ _ _) (eight_part_le _ _ _))

/-- Bounds on all old windows, including the unrestricted matrix. -/
def BandsEight (Λ : Scale V) (ℓ : ℕ) (Y : Option (Set V) → Matrix R C ℝ) (η e : ℝ) : Prop :=
  norm 8 (Y none) ≤ η ∧ ∀ i < ℓ, ∀ t : ℕ, t < Λ.T / width Λ (rankBase Λ * 2^i) + 3 →
    norm 8 (Y (some (band Λ (width Λ (rankBase Λ * 2^i)) t))) ≤ η * decay (rankBase Λ) i e

theorem MarkedRows.bands_eight (hm : MarkedRows Y) (hr : RankPlan Λ J ℓ) {θ η e : ℝ}
    (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ) (h₀ : norm 8 (Y none) ≤ η)
    (h : ∀ k, 2^k ≤ Λ.T+1 → ∀ c < 2^k, norm 8 (Y (some (zone Λ k c))) ≤ η * (((1:ℝ)/2)^k)^θ) :
    BandsEight Λ ℓ Y (2 * 4^θ * η) e := by
  have hη := (norm_nonneg _ _).trans h₀
  have h₁ : (1:ℝ) ≤ 4^θ := Real.one_le_rpow (by norm_num) hθ
  refine ⟨h₀.trans (le_mul_of_one_le_left hη (by linarith)),fun i hi t _ => ?_⟩
  have h₂ := Nat.mul_pos (rankBase_pos Λ) (by positivity : 0 < 2^i)
  let w := width Λ (rankBase Λ * 2^i)
  let k := level Λ.T w
  have hw : 0 < w := Insert.width_pos Λ hr.height h₂
  have hk : w * 2^k ≤ Λ.T+1 := Insert.level_le (Insert.width_le Λ h₂) hw
  have h₃ (c : ℕ) : norm 8 (Y (some (zone Λ k c))) ≤ η * (((1:ℝ)/2)^k)^θ := by
    by_cases hc : c < 2^k
    · exact h k ((Nat.le_mul_of_pos_left _ hw).trans hk) c hc
    · have h₄ : ∀ x, x ∉ zone Λ k c := fun x hx => hc (hx ▸ Insert.dyadic_lt (Λ.height_le x))
      rw [hm.zero h₄,Schatten.norm_zero (by norm_num)]
      positivity
  have h₄ := mul_le_mul_of_nonneg_left (Insert.cell_decay h₂ (hr.scale i hi) hθ he) hη
  refine (hm.cover_eight (band_cover (t := t) hk hw)).trans ((add_le_add (h₃ _) (h₃ _)).trans ?_)
  unfold k w
  linarith

variable [Fintype V] [DecidableEq V] (site : Fin K → V) (m : ℕ)

theorem rows_eight (J : ℕ) (j : Fin K) (I : Option (Set V)) (G : Entry V → C → ℝ) :
    norm 8 (rows site m (Fin.val : Fin (J+1) → ℕ) Λ I j G) ≤ norm 8 (cellRows site m J Λ I j G) := by
  rw [rows_old]
  exact (norm_mul_le_top (by norm_num) _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _ _) (top_old _ _ _))

theorem eightOn_of_bands (J : ℕ) (j : Fin K) {G : Entry V → C → ℝ} (hG : Symmetric G)
    {η e : ℝ} (h : BandsEight Λ ℓ (fun I => cellRows site m J Λ I j G) η e) :
    EightOn (fine K Λ) (rankBase Λ) ℓ (old site m J Λ j G) η e := by
  refine ⟨(rows_eight site m J j none G).trans h.1,fun i hi s t ht => ?_⟩
  rw [old_part site m Λ J j hG _ s t ht]
  refine (eight_part_le _ _ _).trans ?_
  rw [Insert.norm_rows]
  exact (rows_eight site m J j _ G).trans (h.2 i hi t ht)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
