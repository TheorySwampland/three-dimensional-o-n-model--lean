module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Factor
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Integral

/-! A uniform estimate at each interior time with no measurable selection of velocity extensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Set
open Split (Box avg plus minus law base)
open Heat (truncated weightedLoss)
open Coordinate (clip)
open Transport (IsPlan IsOptimal cost point energy Regular volumeDensity)
open Amplify (bad edge)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s₀ : E → ℝ} {D t b h Y : ℝ}
  {d : V → ℝ} {π : Measure ((V → ℝ) × (V → ℝ))}

variable {y : E → ℝ} {C CL ε L M K s : ℝ} {R J₀ : ℕ}


structure Trial (u v : E → V) (J s₀ : E → ℝ) (d : V → ℝ) (D t b h Y : ℝ)
    (π : Measure ((V → ℝ) × (V → ℝ))) (y : E → ℝ) (CL L K M : ℝ) (R J₀ : ℕ)
    (C ε : ℝ) : Prop where
  plan : Ready u v J s₀ d D t b h Y π
  slice : ∀ s ∈ Icc t (1-t), Setting u v J s₀ d D t b h Y π y CL L K M s R
  pred : Prediction D CL C
  Cpos : 0 < C
  CLone : 1 ≤ CL
  slack : 0 < ε
  grow : 16*(J₀+1:ℝ) ≤ √(R:ℝ)
  big : 8*C*(J₀+1:ℝ) ≤ ε*√(R:ℝ)
  thin : 4*h/b ≤ ε/4
  fine : Schedule.noise J₀ ≤ t^2

variable (p : Trial u v J s₀ d D t b h Y π y CL L K M R J₀ C ε)
include p

theorem Trial.at_left : t ∈ Icc t (1-t) :=
  ⟨le_rfl,by linarith only [p.plan.small]⟩

theorem Trial.price_le (hs : s ∈ Icc t (1-t)) :
    price u v J y d L π s ≤ M+(D+2)*Y := by
  have hr := p.slice s hs
  obtain ⟨_,ha⟩ := p.pred hr
  exact ha.price_le hr.net.nonneg hr.pos (by linarith only [hr.small])
    (Schedule.interior hr.pos hs) hr.floor

theorem Trial.work_le (hs : s ∈ Icc t (1-t)) :
    work u v J y d b h π s ≤ ε*M + costFactor D CL C * R * (1+K)^2 *
      (Y + energy (truncated h) π s + totalLoss J₀ (loss π d b h s)) := by
  have hr := p.slice s hs
  obtain ⟨f,hf⟩ := p.pred hr
  have hK := zero_le_one.trans hr.level
  have ht' : t ≤ 1 := by linarith only [hr.small]
  have hZ := p.plan.loss_nonneg s
  have hH := Transport.energy_nonneg (truncated h) π s
  have hl := hf.last hr.net.nonneg hr.pos ht' (Schedule.interior hr.pos hs) hr.floor
    hK hr.exp_le hr.limit p.CLone hr.cut hr.lower hr.width hr.gain p.thin hZ p.fine
  have hY := p.plan.nonneg
  have h₀ := totalLoss_nonneg J₀ hZ
  have h₁ := surcharge_pos hr.net.nonneg p.CLone
  have hu := hf.sum p.Cpos.le hr.gain hY hH hZ hr.posR p.slack p.grow p.big (by positivity) hl
  rw [add_assoc] at hu
  exact hu.trans (add_le_add le_rfl (reprice hr.net.nonneg p.CLone hY hH hK hr.posR h₀))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
