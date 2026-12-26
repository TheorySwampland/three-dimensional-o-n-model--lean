module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Better

/-! The normalized response for every bounded reading on the same stopped law. -/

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

theorem stable {act : ℕ → Record K → Prop} (htime : ∀ ξ, S.time ξ = Schatten.clock act K ξ)
    (h : H.Prior S b) (hl : H.LowPrice S b) :
    Joint.StableColumn S act E.board.Q P.site (fun x => (x.val 0).toNat) m J L R A r.y
      (τ + r.ω) := by
  obtain ⟨γ',c,C',hs⟩ := H.ordered
  obtain ⟨e,hc⟩ := H.cover
  have hA := zero_le_one.trans E.high
  have hL : 2 ≤ L := (by decide : 2 ≤ 10).trans E.first
  have hy := H.fit.positive
  let M := Slice.panel hA ((by decide : (1:ℕ) ≤ 2).trans hL) hy
    E.trunc E.last E.many hs hc
  have ht (f : SpinConfiguration N → ℝ) (hf : Walk.Tame ν.toMeasure f) (hf' : ∀ σ, |f σ| ≤ 1) :
      Slice.Slow (h := E.keep) (hq := E.reg) S E.two E.ne H.hY hf hf' hA hL hy
        E.trunc E.last E.many hs hc (r.plain τ) (r.x^2) :=
    (H.fund hf hf' h hl).plain F.drift rfl M H.fit.extra.le (H.fit.cubic_pos τ)
      (H.fit.residual_le τ) (H.fit.plain_total H.small) H.tiny_plain
  have h₀ := Slice.stable (h := E.keep) (hq := E.reg) S E.two E.ne H.hY hA hL hy
    E.trunc E.last E.many hs hc E.radius E.thin E.positive H.enlarged
    H.layout.positive H.small_mark H.cheap h.fence H.scale H.edge H.positive.le H.small
    H.warm H.warm_small htime F.column (H.fit.error_nonneg H.positive.le)
    (H.fit.response H.small) (H.fit.rising H.positive.le)
    (H.fit.response_price H.positive.le) ht
  exact fun f hf hf' => (h₀ f hf hf').trans (H.fit.stable_price H.positive.le)

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
