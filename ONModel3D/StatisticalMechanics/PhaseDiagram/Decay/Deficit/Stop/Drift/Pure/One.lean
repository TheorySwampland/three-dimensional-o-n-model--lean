module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Table

/-! The pure shift correction on the live pair. Only the posterior second moment
of the shift and the two current diagonal prices enter the bound. -/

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

theorem mean_abs_le_root {v : Ω → ℝ} (hv : Walk.Tame μ v)
    (hm : T.mass j.val ξ ≠ 0) : |T.mean j.val ξ v| ≤ √(T.mean j.val ξ (fun ω => v ω^2)) := by
  have h := T.mean_mul_sq_le (k := j.val) (ξ := ξ) hv (Walk.Tame.const 1)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  simpa only [one_pow,mul_one,Walk.mean_one hm] using h

theorem Snapshot.actual (h : Snapshot T Q site m J Λ j ξ δ C a) :
    Snapshot T Q site m J Λ j ξ δ C (diagonalPrice T Q site m J Λ j ξ) :=
  ⟨h.tame,h.mass,fun I => (h.bound I).trans (h.weak I),fun _ => le_rfl⟩

theorem extra_norm {A : ℝ} (hA : 1 ≤ A) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ 1, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {j : Fin K} {ξ : Record K} {δ : ℝ}
      {a : Mark R → ℝ} {v : Ω → ℝ}, Λ.A=A → Layout Λ J ℓ δ →
      Snapshot T Q site m J Λ j ξ δ C a → Walk.Tame μ v → |T.drift j ξ| ≤ 1/2 →
      D * Lift.price Λ * √(T.mean j.val ξ (fun ω => v ω^2)) ≤ 1/10000 →
      ∀ I I' : Mark R, norm 4 (Lift.block site m J Λ (I.label s w) (I'.label s w) j
        (fun x y => T.extraTable Q j ξ x y v)) ≤
        10000 * (D * Lift.price Λ)^2 * (T.mean j.val ξ (fun ω => v ω^2)) * (a I * a I') := by

  obtain ⟨D,hD,h⟩ := Gauge.price hA
  refine ⟨D*C,one_le_mul_of_one_le_of_one_le hD hC,fun {Ω} _ {μ K m J ℓ R T s w Q site Λ j ξ δ a v}
    hΛ hr hS hv hd hsmall I I' => ?_⟩
  let e := T.mean j.val ξ fun ω => v ω^2
  let σ := T.mean j.val ξ v
  let G := T.pairSeries Q j ξ
  let X := Pair.scalar (-σ) * G
  let H := T.responses Q j ξ v
  have he : 0 ≤ e := T.mean_nonneg fun _ => sq_nonneg _
  have hs : D * Lift.price Λ * C * √e ≤ 1/10000 := by
    rw [mul_right_comm D]; exact hsmall
  have h₁ : ∀ x y, H x y ∅ = 0 := fun x y =>
    Ladder.slope_empty ((Walk.moments_empty _ _ _).trans (Walk.mean_one hS.mass))
      (Walk.moments_empty _ _ _)
  have h₂ : Gauge site m J Λ j a X (D * Lift.price Λ * C * √e * 1) := by
    refine (hS.gauge.scale (-σ)).mono hS.nonneg ?_
    rw [abs_neg,mul_one,mul_one]
    exact (mean_abs_le_root hv hS.mass).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hr.rank.one_le_price) hC))
  have h₃ := h hΛ hr hS hv (Real.sqrt_nonneg e) (Real.sq_sqrt he).ge
  have hp := Lift.price_pos Λ
  have h₄ := h₃.residual (T.natural_responses Q j ξ v) h₁ (T.natural_pair Q j ξ)
    ((Pair.natural_scalar _).mul (T.natural_pair Q j ξ)) (Low.strength_le hd) (by positivity)
    hs zero_le_one hS.gauge h₂
  have h₅ := h₄.2 I I'
  rw [scalar_extra,mul_one,mul_pow,Real.sq_sqrt he] at h₅
  exact h₅.trans_eq (by unfold e; ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
