module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Raw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Bound

/-! Single-step synthesis bounds with either marked side, onset/jump.md (4), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory

variable {Ω Y : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype Y] [DecidableEq Y]
  {K m J ℓ d R r : ℕ} {T : Walk μ K} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ}
  {site : Fin K → ↥(slab s w R)} {Λ : Scale ↥(slab s w R)} {δ C ρ : ℝ}
  {j : Fin K} {ξ : Record K} {a : Mark R → ℝ}
  {Z Z' : Entry ↥(slab s w R) → Y → ℝ} {χ : Cell J K ↥(slab s w R) → ℝ}

namespace Snapshot

variable (h : Snapshot T Q site m J Λ j ξ δ C a)

include h

omit [Fintype Y] [DecidableEq Y] in
theorem value_pair : Pair.value (T.pairSeries Q j ξ) = T.pairTable Q j.val ξ :=
  funext fun x => funext fun y => T.pairSeries_univ j ξ x y h.tame

omit [Fintype Y] [DecidableEq Y] in
theorem realize_pair :
    ∃ Z : Entry ↥(slab s w R) → Old ↥(slab s w R) (J+1) → ℝ,
      Realizes J (T.pairSeries Q j ξ) Z ∧ Lift.Symmetric Z := by
  apply realize
  · rw [h.value_pair]
    exact T.kernel_pair h.tame _ _
  · rw [h.value_pair]
    exact T.pairTable_perm Q ξ j.val

theorem column (hZ : Realizes J (T.pairSeries Q j ξ) Z) (I : Mark R) :
    norm 8 (Lift.cellRows site m J Λ (I.label s w) j Z) ≤ a I := by
  change norm 8 (weighted j
    (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v (I.label s w)) Z) ≤ _
  rw [gram_sqrt (by norm_num),hZ.gram,h.value_pair,show (8:ℝ)/2=4 by norm_num]
  exact h.bound I

theorem row (I : Mark R) (hZ : Realizes J (T.pairSeries Q j ξ) Z)
    (hs : Suborder site m Λ.v j (I.label s w) χ r (T.pairTable Q j.val ξ) ρ (I.size^δ)) :
    norm 7 (weighted j χ Z) ≤ ρ * I.size^δ := by
  rw [← h.value_pair] at hs
  exact hs.norm_base hZ

theorem row_add [NeZero d] (hr : Layout Λ J ℓ δ) (hd : d ≤ 3)
    (hZ : Realizes J (T.pairSeries Q j ξ) Z) (I : Mark R)
    (hs : Suborder site m Λ.v j (I.label s w) χ r (T.pairTable Q j.val ξ) ρ (I.size^δ))
    (hρ : 0 ≤ ρ) (h' : Lift.Adds (Pair.atom d (T.reports Q j ξ)) Z Z') :
    norm 7 (weighted j χ Z') ≤
      (r:ℝ)^3 * (ρ * (3*C*I.size^δ + 3*a I)) := by
  rw [← h.value_pair] at hs
  have hC := (h.nonneg none).trans h.unmarked
  have ha := h.nonneg I
  have hi := I.size_pos
  refine hs.norm_added hZ Λ.v_pos hd h' (by positivity) (by positivity)
    (by positivity) hρ ?_ ?_
  · exact lowMass_reports hd hr.first hr.last h.mass h.tame ((h.bound none).trans h.unmarked)
  · exact lowMass_reports hd hr.first hr.last h.mass h.tame (h.bound I)

end Snapshot

theorem column_add {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D > 0, ∀ {Ω Y : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype Y] [DecidableEq Y]
      {K m J ℓ R : ℕ} {T : Walk μ K} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ}
      {site : Fin K → ↥(slab s w R)} {Λ : Scale ↥(slab s w R)} {δ C : ℝ}
      {j : Fin K} {ξ : Record K} {a : Mark R → ℝ}
      {Z Z' : Entry ↥(slab s w R) → Y → ℝ}, Λ.A = A → Layout Λ J ℓ δ →
      Snapshot T Q site m J Λ j ξ δ C a →
      Realizes J (T.pairSeries Q j ξ) Z → Lift.Symmetric Z → ∀ I : Mark R,
      Lift.Adds (Pair.atom d (T.reports Q j ξ)) Z Z' →
      norm 8 (Lift.cellRows site m J Λ (I.label s w) j Z') ≤ D * Lift.price Λ * (C * a I) := by
  obtain ⟨D,hD,hc⟩ := Lift.cell_eight hA d (by omega)
  refine ⟨D*48,by positivity,fun {Ω Y} _ {μ} _ _ {K m J ℓ R T s w Q site Λ δ C j ξ a Z Z'}
    hΛ hr h hZ hz I h' => ?_⟩
  have hδ := hr.positive
  have hp := Lift.price_pos Λ
  have hC := (h.nonneg none).trans h.unmarked
  have ha := h.nonneg I
  have he : T.mean j.val ξ (fun ω => T.signal j ξ ω ^ 2) ≤ (1:ℝ)^2 := by
    rw [one_pow]
    exact Slice.mean_sq_one (T.tame_signal j ξ) (T.signal_le j ξ) h.mass
  have h₁ := h.lowGain hr hd (T.tame_signal j ξ) zero_le_one he I
  have h₂ := (show (d:ℝ) ≤ 3 by exact_mod_cast hd)
  have h₃ := Lift.bands_eight_of_marks (Lift.marked_cellRows site m J Λ j Z)
    hr.rank hr.height hr.coord (by positivity : 0 ≤ δ/2)
      (show ((d:ℝ)+3)/2 ≤ Λ.A/2 * (δ/2) by linarith [hr.reserve])
      (η := C) fun I' => (h.column hZ I').trans (h.weak I')
  refine (hc hΛ hr.rank site m j (I.label s w) h' hz h₁ h₃ (h.column hZ I)).trans ?_
  have h₄ : (4:ℝ)^(δ/2) ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by linarith [hr.small] : δ/2 ≤ 1)).trans_eq (Real.rpow_one _)
  exact (le_of_eq (by ring : _ = D*12 * Lift.price Λ * (C * a I) * 4^(δ/2))).trans
    ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
