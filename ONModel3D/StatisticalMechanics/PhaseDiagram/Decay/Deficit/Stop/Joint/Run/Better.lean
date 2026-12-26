module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Mark

/-! Closing the scalar thresholds at the chosen scale on the same protocol as the matrix estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover)
open Joint.Control (Setup)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m : ℕ} {A s w τ C p δ D : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s w R) K} {𝒯 : Test i j ν R L J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {r : Rate} {F : Factor A C p} {E : Setup 𝒯 g m (r.y/4)}

namespace Run

variable (H : Run r E F δ D τ) {S : Low.Stop E.board.T}
  {b : ℝ}
local notation "γ" => One.rate P (unit i j ν R)
local notation "v" => P.keepDrift (signal i j _) (g K)
local notation "B₀" => H.scalar S

theorem better (h : H.Prior S b) (hl : H.LowPrice S b) :
    (H.tests S).Better S.chance.tree b r.ε := by
  obtain ⟨γ',c,C',hs⟩ := H.ordered
  obtain ⟨e,hc⟩ := H.cover
  have hA := zero_le_one.trans E.high
  have hL : 2 ≤ L := (by decide : 2 ≤ 10).trans E.first
  have hy := H.fit.positive
  have hF : Walk.Tame ν.toMeasure (fun _ => 1) := Walk.Tame.const 1
  have hf : ∀ _ : SpinConfiguration N, |(1:ℝ)| ≤ 1 := by simp
  let M := Slice.panel hA ((by decide : (1:ℕ) ≤ 2).trans hL) hy
    E.trunc E.last E.many hs hc
  have he (U : Mark R) : (B₀).Exceptional M (fun _ => r.u * Joint.Control.width δ U) :=
    Slice.exceptional (h := E.keep) (hq := E.reg) S E.two E.ne H.hY hF hf hA hL hy
      E.trunc E.last E.many hs hc H.scale H.edge U _ (fun _ => H.step_room U)
  have hfull := H.fund hF hf h hl
  have hz : Four.Credit B₀ M p δ b r.x (10*r.k) :=
    h.scalar.credit H.rate he (H.fit.low_small H.small) hfull F.drift rfl
      (H.fit.cubic_pos τ) H.fit.extra.le (H.fit.total H.small)
  refine hz.better F.peak H.hp H.fit.base h.bound
    (mul_nonneg (by norm_num) H.fit.margin.le) ?_ (H.fit.small_rise H.positive.le H.small)
    H.warm_le (fun U a ha ha' => ?_)
  · linarith only [H.fit.peak]
  · exact Slice.meter (h := E.keep) (hq := E.reg) S E.two E.ne H.hY hF hf hA hL hy
      E.trunc E.last E.many hs hc E.radius E.thin E.positive H.enlarged
      H.layout.positive H.small_mark H.cheap h.fence H.scale H.edge
      H.positive.le H.small U a ha ha'

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
