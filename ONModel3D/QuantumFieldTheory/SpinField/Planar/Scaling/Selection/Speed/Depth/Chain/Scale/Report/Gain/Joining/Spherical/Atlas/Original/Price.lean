module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Array
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An absolute bound for the occupied-site reading at fixed level.
The constant may depend on this finite set of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Network.Flow.Slot (Local)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    (s : Resolution) (m : ℕ) (S : Finset (Fin (s.count m)))

local notation "K" => normalizedKernel Q

variable {τ : ℝ} (g : ∀ i : S, Guard s m i.val τ X.F.protect)
    (y : S → Local X.F u)
open Placement (stack)
open Mark (word)

def entry := (∏ i : S, (g i).expense Δ (y i).val) * bare X (shortened X s m S g y)

theorem measurable_entry : Measurable (entry X s m S g) :=
  (Finset.measurable_prod _ fun i _ => ((g i).measurable_expense Δ).comp
    (measurable_subtypeVal.comp (measurable_pi_apply i))).mul
    ((measurable_bare X).comp (measurable_shortened X s m S g))

theorem entry_eq (φ : Mark.Space ℝ →ₗ[ℝ] ℝ) (hφ : Mark.Agrees φ K Δ)
    (hy : ∀ i, Plain (y i).val) :
    entry X s m S g y = φ (∏ i : S, s.deck m i (y i).val) := by
  have hl := legal_shortened X s m S g y hy
  have hp := plain_shortened X s m S g y
  have he : Mark.word ℝ (fixed X s m S y) = ∏ i : S, s.deck m i (y i).val :=
    word_flatten s m S _
  rw [entry,bare_eq X φ hφ _ hl hp,← he]
  rw [hφ _ (Submodule.subset_span ⟨_,Mark.plain_interior X.h.fit hl hp,rfl⟩),
    hφ _ (Submodule.subset_span ⟨_,fixed_inside X s m S g y hy,rfl⟩)]
  rw [he,shortened,word_flatten,map_prod (Mark.encode Δ),map_prod (Mark.encode Δ)]
  rw [prod_congr rfl (fun i (_ : i ∈ univ) => (g i).rescale Δ (y i).val)]
  rw [Finset.prod_smul,map_smul,smul_eq_mul]

theorem entry_bound (hd : 0 < Δ) (he : τ^Δ = Real.exp η.val) :
    ∃ C > (0:ℝ), ∀ y : S → Local X.F u, (∀ i, Plain (y i).val) →
      |entry X s m S g y| ≤ C * ∏ i, Slot.price X.F η.val (y i).val := by
  choose B hB hp using fun i => (g i).paid_bound Δ X.h.fit X.h.upper hd he
  let b := max 1 ‖X.o‖
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨b * ∏ i, B i,mul_pos hb (prod_pos fun _ _ => hB _),fun y hy => ?_⟩
  have h := bare_bound X _ (plain_shortened X s m S g y)
  have hc := X.F.cost_pos
  have h₁ := prod_le_prod₀
    (fun i (_ : i ∈ univ) => mul_nonneg ((g i).expense_pos Δ (y i).val).le (pow_pos hc _).le)
    (fun i _ => hp i (y i) (hy i))
  rw [prod_mul_distrib,prod_mul_distrib] at h₁
  have hh := prod_pos (fun i (_ : i ∈ univ) => (g i).expense_pos Δ (y i).val)
  rw [entry,abs_mul,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left h hh.le).trans ?_
  rw [shortened,cost_flatten,mul_left_comm _ (max 1 ‖X.o‖),mul_assoc b]
  exact mul_le_mul_of_nonneg_left h₁ hb.le

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
