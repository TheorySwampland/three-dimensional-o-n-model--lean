module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Lift

/-! A null observation in the two-sided shifted experiment gives
a zero of the physical pair reading at the rounded heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis

open Filter MeasureTheory StatisticalMechanics
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure)
open Wall.Separation.Patch (Reading Valid normalizedLaw mass_positive)
open Wall.Separation.Patch (inserted)
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Axial (far conjugate)
open scoped Topology

local notation "Idx" => ℕ × ℕ
variable {Γ : Type*} [AddCommGroup Γ] {U : Ultrafilter ℕ} {L : Ultrafilter Idx}
    {u : ℕ → ℕ} {t e a b : ℝ} {m : ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Sector P Γ} {A : Frame P (U : Filter ℕ)} {G : Delete.Exterior.Motion P}
    {D : Label Γ → Requirement P (U : Filter ℕ) u} {k : Label Γ}
    {Y : H.Family (Ratio.frame A G) D}


theorem moved_identification (hr : Ready Y k m)
    (hn : Tendsto u (U : Filter ℕ) atTop) (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ))
    (hb : 0 < b) (hab : b < a) (ha : a < far m)
    (W : Idx → Reading) :
    ∀ᶠ z in (L : Filter Idx),
      (∫ σ, W z σ ∂(fieldMeasure (transported Y k m ((a+b)/2) ((a-b)/2) z k.val)).toMeasure) =
      weight H k m * pair W (top Y k) (base Y k)
        (high u (far m) b a ∘ Prod.snd) (bottom u a b ∘ Prod.snd) z := by
  have h₁ : 0 < (a-b)/2 := by linarith
  have h₂ : 0 < (a+b)/2 := by linarith
  filter_upwards [translated hr hn h₁ (by linarith) hl ((a+b)/2) k] with z hz
  rw [raw,pair,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [Function.comp_apply,high,bottom]
  rw [hz.1,hz.2,Plane.height,Nat.cast_add,Nat.cast_one,
    Int.natCast_floor_eq_floor (mul_nonneg h₂.le (Nat.cast_nonneg _)),
    Int.natCast_floor_eq_floor (mul_nonneg h₁.le (Nat.cast_nonneg _)),ite_eq_right ha.ne]
  rw [mul_assoc (far m ^ _) _ _,mul_assoc (far m ^ _) _ _]
  rfl

theorem moved_zero (hr : Ready Y k m) (hf : Fields Y)
    (hn : Tendsto u (U : Filter ℕ) atTop) (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ))
    (hb : 0 < b) (hab : b < a) (ha : a < far m)
    (W : Idx → Reading)
    (hz : Tendsto (fun z => ∫ σ, W z σ ∂Pass.law Y k m t (a-t) (t-b) k.val z)
      (L : Filter Idx) (𝓝 0)) :
    Tendsto (pair W (top Y k) (base Y k)
      (high u (far m) b a ∘ Prod.snd) (bottom u a b ∘ Prod.snd)) (L : Filter Idx) (𝓝 0) := by
  have hδ : 0 < (a-b)/2 := by linarith
  obtain ⟨c,hc,hm⟩ := transported_mass hr hn hδ (by linarith) hl hf ((a+b)/2) k.val
  simp only [Pass.law,Pass.moved,inserted,show t+(a-t-(t-b))/2 = (a+b)/2 by ring,
    show (a-t+(t-b))/2 = (a-b)/2 by ring] at hz
  have h := raw_zero (W := W) (M := fun z => transported Y k m ((a+b)/2) ((a-b)/2) z k.val)
    hc hm hz
  have hw : 0 < weight H k m := by unfold weight far; positivity
  have hv := h.const_mul (weight H k m)⁻¹
  rw [mul_zero] at hv
  refine hv.congr' ?_
  filter_upwards [moved_identification hr hn hl hb hab ha W] with i hi
  rw [hi,inv_mul_cancel_left₀ hw.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis
end
