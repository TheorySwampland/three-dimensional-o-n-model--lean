module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Report.Observation

/-! The inputs on a fixed protocol, uniformly in all later choices of
the stopping rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Observation

open MeasureTheory Matrix Finset Ladder Report Filter
open Schatten (norm)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
  (rate rate_le raw_eq scaled_le)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ} {τ a : ℝ}
  {P : Protocol ↥(slab s w R) K} {g : ℕ → Record K → SpinConfiguration N → ℝ} {b C : ℝ}
  (O : Observation i j ν P g m τ)

/-- Static data and the number of reports needed by the low tests. -/
structure Prepared (O : Observation i j ν P g m τ) (δ a b σ : ℝ) : Prop where
  enough : Enough i j ν (slab s w R) R m τ a δ σ
  errors : ∀ (S : Low.Stop O.walk) (ξ : Record K), Errors (S.path O.plan.tame ξ) i j ν δ σ
  static : ∀ (S : Low.Stop O.walk) (ξ : Record K), Static ((O.plan.family S).F ξ) b

theorem z₂ : O.plan.Z₂ = pair i j ν R s w := rfl

theorem z₃ : O.plan.Z₃ = triple i j ν R s w := by simp only [plan]

theorem flow (S : Low.Stop O.walk) (ξ : Record K) :
    (O.plan.family S).F ξ = (S.path O.plan.tame ξ).rebase (pair i j ν R s w)
      (triple i j ν R s w) := by
  rw [← O.z₂,← O.z₃]
  rfl

theorem prepare (hR : 0 < R) (hs : s ≤ 1) (hw : 1/R ≤ w) (hw' : w ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : δ ≤ c) (hσ : 0 ≤ σ) (hP : Zero.Pinched i j ν R C)
    (hZ : C * w^(1/1000:ℝ) ≤ b) (hi : Initial i j ν R w cost c σ)
    (hcost : P.total (signal i j _) ν.toMeasure (fun ξ ω => 1 - g K ξ ω) ≤ cost)
    (hm : Many i j ν R m w τ a δ σ) : O.Prepared δ a b σ where
  enough := hm s hs
  errors S := hi.errors hR hs hσ hδ hδ' hc O.keep
    (signal_amp O.dimension O.distinct _) O.reg hcost S O.plan.tame
  static S ξ := by
    rw [O.flow]
    exact static_rebase hP hs hw hw' hZ (S.path O.plan.tame ξ)

namespace Prepared

variable {O} (H : O.Prepared δ a b σ)
include H

theorem phase (S : Low.Stop O.walk) (ξ : Record K) (k : Level R) :
    √(4 / m) * norm 2 (Low.initThree ((O.plan.family S).F ξ)) ≤ a/100 * level k := by
  rw [Low.initThree,O.plan.first_triple,O.z₃]
  unfold triple
  exact H.enough.step k

theorem small {z : ℝ} {act : ℕ → Record K → Prop}
    (u : Guard P (signal i j _) ν.toMeasure (g K) z act) (hz : z ≤ 1) :
    O.plan.Small (u.system O.keep O.reg) δ σ := by
  let S := u.system O.keep O.reg
  have h (ξ : Record K) := H.enough.change S O.plan.tame
    (scaled_le O.dimension O.distinct O.strength) ξ (O.push u hz ξ)
  refine ⟨fun ξ => ?_,fun ξ => ?_,fun ξ I => (h ξ I).1,fun ξ I => (h ξ I).2⟩
  · rw [O.z₂]
    exact (H.errors S ξ).two
  · rw [O.z₃]
    unfold triple
    exact (H.errors S ξ).three

omit H in
theorem cut_rebase {V : Type} (F : Low.Flow V K) {k} (hk : k ≤ F.τ)
    (Z : V → V → ℝ) (U : V → V → V → ℝ) :
    (F.rebase Z U).cut k hk = (F.cut k hk).rebase Z U := rfl

omit H in
theorem segment_flow (O : Observation i j ν P g m τ) (S : Low.Stop O.walk)
    (ξ : Record K) {k} (hk : k ≤ S.time ξ) :
    O.plan.segment S ξ k hk = ((S.path O.plan.tame ξ).cut k hk).rebase
      (pair i j ν R s w) (triple i j ν R s w) := by
  rw [← O.z₂,← O.z₃]
  exact cut_rebase (S.path O.plan.tame ξ) hk _ _

theorem margin (hδ : 0 < δ) (hδ' : δ ≤ 1/32) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hc : 4*σ+b ≤ 1/4) (k : ℕ) (hk : k < K) (ξ : Record K)
    (hi : O.plan.inside δ a k ξ) :
    Margin P m k (center P (signal i j _) ν.toMeasure (g K) k ξ)
      (scaled i j ν R (slab s w R)) δ := by
  obtain ⟨S,hS,h⟩ := hi hk
  refine margin_of_changes (Q := O.plan.Q) (γ := O.plan.g S ξ) (start := O.start) O.keep O.reg O.plan.tame
    O.faces.site O.faces.ordered O.faces.positive hδ hδ' ha hb hc hk S hS
    (H.errors S ξ) ?_ ?_
  · rw [← O.flow]
    exact H.static S ξ
  · intro I
    have hm := h.moving I
    rw [segment_flow] at hm
    exact hm

end Prepared

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Observation
end
