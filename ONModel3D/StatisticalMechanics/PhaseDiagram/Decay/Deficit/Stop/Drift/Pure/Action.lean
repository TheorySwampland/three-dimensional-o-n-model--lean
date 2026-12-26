module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Gauge

/-! The six homogeneous multipliers are bounded on the same space of paired marked
rectangles. Only the new factor or the old factor carries the first-slot gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value scalar Natural turn piece)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {j : Fin K} {ξ : Record K}
  {p δ B C c c' D e : ℝ} {a : Mark R → ℝ}
  {F G : Form ↥(slab s w R)}

namespace Gauge

theorem bands (h : Gauge site m J Λ j a F c) (hr : Layout Λ J ℓ δ)
    (ha : ∀ I, 0 ≤ a I) (hw : ∀ I, a I ≤ C*I.size^(δ/2)) (I' : Mark R) {b : ℝ}
    (hb : b ≤ Λ.A/2*(δ/2)) :
    Lift.Bands Λ ℓ (fun I => Lift.block site m J Λ I (I'.label s w) j (value F))
      (2 * 4^(δ/2) * (c*C*a I')) b := by
  have hδ := hr.positive
  have h₁ : Lift.MarkedRows (fun I => Lift.block site m J Λ I (I'.label s w) j (value F)) := by
    simp only [Lift.block_eq]
    exact Lift.marked_cellRows _ _ _ _ _ _
  refine h₁.of_marks hr.rank hr.height hr.coord (by positivity) hb fun I => ?_
  exact (h.2 I I').trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hw I) (ha I')) h.1).trans_eq (by ring))

theorem left {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {j : Fin K} {ξ : Record K} {δ C c e : ℝ}
      {a : Mark R → ℝ} {F : Form ↥(slab s w R)} {v : Ω → ℝ}, Λ.A=A → Layout Λ J ℓ δ →
      Snapshot T Q site m J Λ j ξ δ C a → Walk.Tame μ v → 0 ≤ e →
      T.mean j.val ξ (fun ω => v ω^2) ≤ e^2 →
      Natural F → Gauge site m J Λ j a F c →
      Gauge site m J Λ j a (piece true d (T.responses Q j ξ v) * F) (D * Lift.price Λ * C * e * c) := by
  obtain ⟨D,hD,h⟩ := Lift.norm_cell_add hA d (by omega)
  refine ⟨D*48,by positivity,fun {Ω} _ {μ K m J ℓ R T s w Q site Λ j ξ δ C c e a F v}
    hΛ hr hS hv he he' hF hf => ?_⟩
  have hp := Lift.price_pos Λ
  have hC := (hS.nonneg none).trans hS.unmarked
  have hc := hf.1
  refine ⟨by positivity,fun I I' => ?_⟩
  let b := Lift.column site m J Λ (I'.label s w) j
  have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  have hB := hf.bands hr hS.nonneg hS.weak I'
    (by linarith [hr.reserve] : ((d:ℝ)+3)/2 ≤ Λ.A/2*(δ/2))
  have hM := hf.2 I I'
  simp only [Lift.block_eq] at hM hB ⊢
  have h₁ := Lift.adds_single (T.natural_responses Q j ξ v) hF d Report.table b
  refine (h hΛ hr.rank site m j (I.label s w) h₁ ?_ (hS.lowGain hr hd hv he he' I)
    hB hM).trans ?_
  · intro k π x y
    dsimp only
    rw [hF.perm]
  · have ha := hS.nonneg I
    have hb := hS.nonneg I'
    refine le_trans (le_of_eq (by ring : _ = (2 * 4^(δ/2)) *
      (D * 6 * Lift.price Λ * C * e * c * (a I * a I')))) ?_
    exact (mul_le_mul_of_nonneg_right hr.price (by positivity)).trans_eq (by ring)

theorem turn_iff : Gauge site m J Λ j a (turn F) c ↔ Gauge site m J Λ j a F c := by
  refine ⟨fun h => h.flip.congr (fun x y _ _ => ?_),fun h => h.flip⟩
  rw [Pair.value_turn,Pair.value_turn]

end Gauge

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
