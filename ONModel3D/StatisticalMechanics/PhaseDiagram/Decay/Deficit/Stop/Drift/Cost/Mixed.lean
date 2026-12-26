module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Paid

/-! The mixed variation has a constant chosen before the position of the slab.
A crude estimate using all endpoint weights suffices because this term contains a raw
gain. See work/deficit.md, discrete remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value Natural)
open Ladder.Lift (price block sheet)
open LowSplit (power rate fractionPower)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R d n n' : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B C A E a b c c' D D' : ℝ}
  {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}
  {I I' : Mark R} {P : LowSplit S Q site m Λ p δ B a}

theorem mark_power (I : Mark R) (hδ : 0 ≤ δ) :
    ((R:ℝ)+1)^(-δ) ≤ I.size^δ := by
  rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hδ
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rcases I with _ | t
  · change 1 ≤ (1:ℝ) * ((R:ℝ)+1)
    linarith [Nat.cast_nonneg (α := ℝ) R]
  · exact t.width_floor

theorem two_floor (U : Schatten.Tree (Record K)) (hp : 0 < p) (hδ : 0 ≤ δ) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (I I' : Mark R) :
    Two U p δ B a I I' (fun _ => a * ((R:ℝ)+1)^(-2*δ)) := by
  have hi := I.size_pos
  have hj := I'.size_pos
  have h₁ : One U p δ B a I (fun _ => a * I.size^δ) :=
    One.of_const hp hB ha hδ (fun _ => by positivity) fun _ => le_rfl
  have h₂ : One U p δ B 1 I' (fun _ => I'.size^δ) :=
    One.of_const hp hB zero_le_one hδ (fun _ => by positivity) fun _ => by rw [one_mul]
  have h₃ := h₁.mul hp ha zero_le_one h₂
  rw [mul_one] at h₃
  refine h₃.le hp.le (fun _ => by positivity) (fun _ => ?_)
  rw [show -2*δ = -δ + -δ by ring,Real.rpow_add (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mark_power I hδ) (mark_power I' hδ)
    (by positivity) (by positivity)) ha

theorem charged_mixed (J R : ℕ) {y : ℝ} (hy : 0 < y) :
    ∃ X ≥ 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m ℓ : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B C E a b : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ},
      Λ.v=y → Inputs P J ℓ v g C E → (∀ x ω, |Q x ω| ≤ 1) →
      (∀ j : Fin K, ∀ ξ, j.val < S.time ξ → T.wide j.val ξ (fun _ => 1) ≤ 2) →
      (∀ j ξ ω, |T.raw j ξ ω| ≤ b) → 0 ≤ b → b ≤ 1 →
      X*b*((K:ℝ)*b^2 + E^2) ≤ a * ((R:ℝ)+1)^(-2*δ) →
      ∀ I I' : Mark R, Charged P J I I' 1 1 a
        (fun j ξ x y => T.mixedTable Q j ξ x y (v j ξ)) := by
  obtain ⟨D,hD,h₀⟩ := Walk.mixed_uniform (le_refl (1:ℝ)) J
  let X := Slice.total R J y * D * 6
  have hT := Slice.total_nonneg R J hy
  have hX : 0 ≤ X := by unfold X; positivity
  refine ⟨X,hX,fun {Ω} _ {μ K m ℓ T S s w Q site Λ p δ B C E a b P v g}
    hv h hQ hw hb hb₀ hb₁ hsmall I I' => ?_⟩
  let x (j : Fin K) (ξ : Record K) := X * b * (b^2 + S.shiftSize v j ξ ^ 2)
  have hx (j ξ) : 0 ≤ x j ξ := by unfold x; positivity
  refine charged_variation hx (fun j ξ ξ' h' => ?_) (fun j ξ hj => ?_)
    (two_floor _ h.positive h.layout.positive.le h.provisional h.nonneg I I') fun ξ => ?_
  · unfold x
    rw [S.shiftSize_known h.signal j ξ ξ' h']
  · have h₁ : 0 ≤ T.wide j.val ξ (fun _ => 1) :=
      div_nonneg (integral_nonneg fun ω => mul_nonneg (T.shadow_nonneg j.val ξ ω) zero_le_one)
        (T.mass_nonneg _ _)
    have h₂ := h₀ T j ξ (h.tame j ξ) (h.signal j ξ) (hb j ξ) hb₀ hb₁ P.tame hQ
      (S.good ξ j hj).1 (S.good ξ j hj).2.1 (S.small ξ j hj)
    have h₃ : totalSquare J Λ.A Λ.L Λ.T Λ.height Λ.v ≤ Slice.total R J y := by
      rw [h.layout.height,hv]
      exact Slice.total_le _ _ _ _ hy
    refine (norm_four_le_two _).trans ((raise_norm_le _
      (labelWeight_sq_le site m Λ.v_pos (I.label s w))
      (labelWeight_sq_le site m Λ.v_pos (I'.label s w))
      (by positivity : 0 ≤ D * (b * (b + T.mean j.val ξ (fun ω => |v j ξ ω|))^2 *
        (1 + T.wide j.val ξ (fun _ => 1)))) fun a b _ _ =>
          h₂ _ _ (Nat.le_of_lt_succ a.1.isLt) (Nat.le_of_lt_succ b.1.isLt)).trans ?_)
    unfold x
    rw [Low.Stop.shiftSize,Low.upTo_of_lt hj]
    have h₄ : (b + T.mean j.val ξ (fun ω => |v j ξ ω|))^2 ≤
        2 * (b^2 + (T.mean j.val ξ fun ω => |v j ξ ω|)^2) := by
      nlinarith [sq_nonneg (b - T.mean j.val ξ (fun ω => |v j ξ ω|))]
    refine (mul_le_mul h₃ (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left h₄ hb₀) (add_le_add_right (hw j ξ hj) 1)
        (by positivity) (by positivity)) hD) (by positivity) hT).trans_eq ?_
    unfold X; ring
  · refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hx j ξ).trans ?_
    simp only [x,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right (h.shift_le ξ) _)
      (by positivity : 0 ≤ X*b)).trans hsmall

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
