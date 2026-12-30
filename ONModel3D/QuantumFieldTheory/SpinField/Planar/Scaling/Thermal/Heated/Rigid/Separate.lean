module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Slot

/-! The angular estimate for a separated insertion and arbitrarily
many magnetic legs. No separation between the two copies of any leg
is required, even on a fixed row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Stress Stress.Fixed
open Detect (prediction Row)
open Heat (cosine)
open Heat.Angle (placement)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

theorem separated_bound : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
    ∀ (β : ℝ) (ν : Collision.State), Row β ν → ∀ (R r : ℕ) (N : ℝ), 0 < R → 2 ≤ r →
      (2*r:ℝ) * m β ≤ 1 → 0 ≤ N →
      ∀ p : Charge Site, 0 < readCharge ν p → Reader β R (outer ν p) →
      Bounded β (outer ν p) R N → ∀ (I : Type) [Fintype I] [DecidableEq I]
        (z : Option I → Site) (s : I → Bool), Inside R R z (fun _ => 2*r+1) →
        ∀ q : Charge Site, Local q (2*r+1) → ∀ b : ℝ,
          let w := fun x : Slots I r => charges (z ∘ some) s x
          let a := shifted (z none) q
          let h := prediction β (fun σ => cosine q σ - b) (2*r+1)
          (∑ x, |placement (readCharge ν) p a b (w x) (w x)|)^2 ≤
            A * outer ν p (cosine a) * h * N *
              (D * ((box r).card * level β r ^ 2)^2) ^ Fintype.card I := by
  obtain ⟨C,hC,hc⟩ := insert_bound
  obtain ⟨L,hL,hl⟩ := placement_bound
  obtain ⟨D,hD,hd⟩ := fee_square
  have hC₀ := zero_lt_one.trans_le hC
  have hL₀ := zero_lt_one.trans_le hL
  refine ⟨2*L*C^2,C^2*D,by positivity,by positivity,?_⟩
  intro β ν hν R r N hR hr hm hN p hp hread hB I _ _ z s hz q hq b w a h
  have hb := Length.in_band hν.band
  have hp₀ (x y : Slots I r) : 0 ≤ C * fee β C x y :=
    mul_nonneg hC₀.le (fee_nonneg hb hC₀.le x y)
  have ho := outer_nonneg hν hp a
  have hh : 0 ≤ h := Detect.prediction_nonneg _ _
  refine (hl β ν hν R R N hR hN p a hp hread hB b h _ w (fun x y => C * fee β C x y)
    hp₀ ?_).trans ?_
  · intro l M hM hl hB x y u hu
    obtain ⟨f,rfl,hf,hf'⟩ := merged_word hb (z ∘ some) s x y hu
    have bound (H : Observable) (hH : Continuous H) (hs : DependsOn H (box (2*r+1) : Set Site)) :
        |l (fun σ => cosine (∏ i, shifted ((z ∘ some) i) (f i)) σ * H (moveSpin (z none) σ))| ≤
          M * (C * fee β C x y) * prediction β H (2*r+1) := by
      refine (hc β ⟨hν.pos.le,hν.le⟩ R R l M hR hM hl hB _ z _ f H hz hf hH hs).trans ?_
      have hfee : (∏ i, C * size β (f i) (2*r+1)) ≤ fee β C x y :=
        prod_le_prod₀ (fun i _ => mul_nonneg hC₀.le (size_nonneg ..)) fun i _ =>
          mul_le_mul_of_nonneg_left (hf' i) hC₀.le
      refine (mul_le_mul_of_nonneg_left hfee (mul_nonneg hM
        (mul_nonneg hC₀.le (Detect.prediction_nonneg _ _)))).trans_eq ?_
      ring
    constructor
    · have hx := bound (fun _ => 1) continuous_const (fun _ _ _ => rfl)
      simp only [mul_one] at hx
      exact hx.trans (mul_le_of_le_one_right (mul_nonneg hM (hp₀ x y))
        (prediction_le_one (by omega) continuous_const (fun _ => by simp)))
    exact bound (fun σ => cosine q σ - b) ((cosine q).continuous.sub continuous_const)
      (fun _ _ he => congrArg (· - b) (hq.part 0 he))
  have hs := hd β hν.band r hr hm C I
  simp only [mul_pow C,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg C)) hL₀.le)
    (mul_nonneg hh hN)) (mul_nonneg zero_le_two ho)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
