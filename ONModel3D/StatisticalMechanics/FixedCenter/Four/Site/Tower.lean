module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Bound

/-! An adapted weight may be paired against the prior prediction of the
magnetization instead of the full table. This covers both terminal and
intermediate charges of a scan. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Sweep (Table first second outer lift Knows Tame Data pendantData integral_mag
  tame_indicator integral_pendantData continuous_outer cube_outer)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  (β : ℝ) (p : Site →+ T) (s h : ℝ) (x : T) (hab : a ≠ b)
  {R : (Vertex T → Spin N) → Finset (Vertex T)}

local notation "D" => pendantData β p s h hab
local notation "Z" => Table (Vertex T) (Residual a b)
local notation "X" => (fun z : Z => first β p s h x hab (R (lift hab z)) (lift hab z))
local notation "Δ" => (fun z : Z => second c β p s h x hab (R (lift hab z)) (lift hab z))
local notation "Q" => (fun z : Z => harmonic β p s h x hab (R (lift hab z)) (lift hab z))

theorem visit_tower (hR : Adapted a b R) (hl : Record.Levels R) {G : Z → ℝ} (hG : Tame G)
    (hk : Knows (fun z => R (lift hab z)) G) :
    ∫ z, G z * Data.mag D (.inr x) z ∂Data.law D =
      ∫ z, G z * X z ∂Data.law D := by
  obtain ⟨K, hK⟩ := hG.bounded
  refine (integral_mag hab β p s h hG _).trans (Eq.trans ?_ (integral_pendantData hab β p s h
    (f := fun z => G z * X z) (hG.measurable.mul (measurable_first hab β p s h x hl))).symm)
  have he (σ : Vertex T → Spin N) : X (outer a b σ) = first β p s h x hab (R σ) σ :=
    lift_look hab hR (pendantAction β p a b s h) _ σ
  dsimp only at he
  simp only [he]
  exact (Record.mean_adapted_look hab (Moderate.Site.continuous_pendant β p s h)
    (Sweep.continuous_axis (.inr x) a) hR hl
    (knows_outer hab hR hk) (hG.measurable.comp (continuous_outer a b).measurable)
    fun σ => hK _ (cube_outer σ)).symm

variable {β s h} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
  (hl : Record.Levels R) {A : Set (Table (Vertex T) (Residual a b))} (hA : MeasurableSet A)
  (hx : ∀ z : Table (Vertex T) (Residual a b), z ∈ A → .inr x ∉ R (lift hab z))

include hβ hs hs1 hh hh1 hl hA hx in
theorem tame_center (hca : c ≠ a) : Tame (A.indicator fun z : Z => Δ z / X z) :=
  tame_indicator hA ((measurable_second hab β p s h x c hl).div
    (measurable_first hab β p s h x hl)) zero_le_one fun z hz _ =>
    abs_ratio p x hab hβ hs hs1 hh hh1 hca (lift hab z) (hx z hz)

include hβ hs hs1 hh hh1 hl hA hx in
theorem tame_charge : Tame (A.indicator fun z : Z => X z ^ 2 / Q z) :=
  tame_indicator hA (((measurable_first hab β p s h x hl).pow_const 2).div
    (measurable_harmonic hab β p s h x hl)) (ceiling_nonneg N h) fun z hz _ => by
      have hb := price_bounds p x hab hβ hs hs1 hh hh1 (lift hab z) (hx z hz)
      exact (abs_of_nonneg hb.1).trans_le hb.2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
