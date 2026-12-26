module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Column
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Sum

/-! The full heat at a fixed observation, tested on an arbitrary matrix. The two
insertions act on the two synthesis operators separately. See onset/jump.md (1), (3)–(5). -/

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
  {site : Fin K → ↥(slab s w R)} {Λ : Scale ↥(slab s w R)} {δ C ρ D : ℝ}
  {j : Fin K} {ξ : Record K} {a : Mark R → ℝ}
  {Z : Entry ↥(slab s w R) → Y → ℝ} {χ : Cell J K ↥(slab s w R) → ℝ}
  {I I' : Mark R}

namespace Snapshot

variable (h : Snapshot T Q site m J Λ j ξ δ C a) (hr : Layout Λ J ℓ δ)
  (hs : Suborder site m Λ.v j (I.label s w) χ r (T.pairTable Q j.val ξ) ρ (I.size^δ))
  (hρ : 0 ≤ ρ) (hD : 0 ≤ D)

include h hr hs hρ hD

theorem homogeneous [NeZero d] (hd : d ≤ 3) (hZ : Realizes J (T.pairSeries Q j ξ) Z)
    (I' : Mark R) (hc : ∀ Z' : Entry ↥(slab s w R) → Y → ℝ,
      Lift.Adds (Pair.atom d (T.reports Q j ξ)) Z Z' →
      norm 8 (Lift.cellRows site m J Λ (I'.label s w) j Z') ≤
        D * Lift.price Λ * (C * a I')) :
    let c := labelWeight (J := J) site m Λ.A Λ.L Λ.T Λ.height Λ.v (I'.label s w)
    let u := Jump.cost D r (Lift.price Λ) ρ C (I.size^δ) (a I) (a I')
    let F := Pair.single d (T.reports Q j ξ) (T.pairSeries Q j ξ)
    Row.Jump (raise Report.final χ c Report.table j F) (u^2) ∧
      Row.Jump (raise Report.final χ c Report.table j (fun x y => F y x)) (u^2) := by
  intro c u F
  have hi := I.size_pos
  have hC := (h.nonneg none).trans h.unmarked
  have hx := h.nonneg I
  have hy := h.nonneg I'
  have hp := hr.rank.one_le_price
  obtain ⟨_,_,h₁,h₂⟩ := Jump.costs hD hs.order hp hρ hC (Real.rpow_nonneg hi.le δ) hx hy
  obtain ⟨Z',hz⟩ := exists_adds (Pair.atom d (T.reports Q j ξ)) Z
  have he : ∀ x y : Entry ↥(slab s w R), x.1 ≤ J → y.1 ≤ J →
      ∑ t, Z' x t * Z y t = F x y :=
    hZ.single (T.natural_reports Q j ξ) (T.natural_pair Q j ξ) hz
  constructor
  · rw [← weighted_product j.val χ c he]
    intro L _ X
    exact Row.Jump.grow (Row.jump_product _ _ (h.row_add hr hd hZ I hs hρ hz) (h.column hZ I'))
      (by positivity) h₁ X
  · have he' : ∀ x y : Entry ↥(slab s w R), x.1 ≤ J → y.1 ≤ J →
        ∑ t, Z x t * Z' y t = F y x := by
      intro x y h₃ h₄
      rw [← he _ _ h₄ h₃]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [← weighted_product j.val χ c he']
    intro L _ X
    exact Row.Jump.grow (Row.jump_product _ _ (h.row I hZ hs) (hc Z' hz))
      (by positivity) (h₂ D hD le_rfl) X

theorem single_step (hd : |T.drift j ξ| ≤ 1/2)
    (hZ : Realizes J (T.pairSeries Q j ξ) Z) (I' : Mark R)
    (hc : ∀ d : ℕ, ∀ [NeZero d], d ≤ 3 → ∀ Z' : Entry ↥(slab s w R) → Y → ℝ,
      Lift.Adds (Pair.atom d (T.reports Q j ξ)) Z Z' →
      norm 8 (Lift.cellRows site m J Λ (I'.label s w) j Z') ≤
        D * Lift.price Λ * (C * a I')) :
    Row.Jump (raise Report.final χ (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v
      (I'.label s w)) Report.table j (T.heat Q j ξ))
        ((32 * Jump.cost D r (Lift.price Λ) ρ C (I.size^δ) (a I) (a I'))^2) := by
  have hi := I.size_pos
  have hC := (h.nonneg none).trans h.unmarked
  have hx := h.nonneg I
  have hy := h.nonneg I'
  have hp := hr.rank.one_le_price
  obtain ⟨h₁,h₂,_⟩ := Jump.costs hD hs.order hp hρ hC (Real.rpow_nonneg hi.le δ) hx hy
  rw [funext (fun x => funext (T.heat_unexpanded j ξ h.tame h.mass x))]
  intro L _ X
  refine Jump.combine (F := fun d => Pair.single d (T.reports Q j ξ) (T.pairSeries Q j ξ))
    hd ?_ ?_ (fun d _ hd' => h.homogeneous hr hs hρ hD hd' hZ I' (hc d hd')) X
  · have h₃ := T.kernel_positive j ξ h.tame
    have h₄ := T.kernel_difference j ξ h.tame
    intro L₁ _ X₁
    refine Row.Jump.grow (Row.jump_positive h₃
      (Row.sqrt_double_le (by norm_num) h₃ h₄ hs.full)
      (Row.sqrt_double_le (by norm_num) h₃ h₄ (h.bound I'))) (by positivity) h₁ X₁
  · have h₃ : |1 + T.drift j ξ| ≤ 2 := by
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    intro L₁ _ X₁
    refine Row.Jump.grow (Row.Jump.scale_sq (Row.jump_positive
      (T.kernel_pair h.tame j.val ξ) hs.full (h.bound I')) h₃) (by positivity) h₂ X₁

end Snapshot

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
