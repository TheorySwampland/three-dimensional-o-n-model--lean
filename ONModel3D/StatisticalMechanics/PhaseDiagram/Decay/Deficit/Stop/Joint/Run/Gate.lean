module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Paired
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Current
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Finish.Result

/-! Testing all three parts of the interior at the same history, with the whole active face protected. -/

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

open Joint (Threshold Closed)
open Joint.Control (fixed)

namespace Run

variable (H : Run r E F δ D τ) {S : Low.Stop E.board.T}
  {f : ℕ → Record K → Prop} {a Z q z : ℝ}

local notation "g₁" => One.rate P (unit i j ν R)
local notation "v₁" => P.keepDrift (signal i j _) (g K)

/-- The matrix test, the scalar test, and the low phase tests on this report. -/
def gate (a : ℝ) (f : ℕ → Record K → Prop) (k : ℕ) (ξ : Record K) :=
  E.board.inside (fixed 𝒯) a δ k ξ ∧ H.inside k ξ ∧ f k ξ

theorem gate_known (a : ℝ) (hf : ∀ k, Known k (f k)) (k : ℕ) :
    Known k (H.gate a f k) := by
  intro ξ η he
  simp only [gate,E.board.known_inside _ _ _ (Joint.Control.known_fixed _) k ξ η he,
    H.known k ξ η he,hf k ξ η he]

abbrev act (a z : ℝ) (f : ℕ → Record K → Prop) :=
  Joint.allow P (signal i j _) ν.toMeasure (g K) z (H.gate a f)
    (Fence 𝒯 E.keep E.reg D (r.y/4))

def Protected (H : Run r E F δ D τ) (a z : ℝ) (f : ℕ → Record K → Prop) : Prop :=
  ∀ k < K, ∀ ξ, (∀ l ≤ k, Joint.Exterior P (signal i j _) ν.toMeasure (g K) z l ξ ∧
    H.gate a f l ξ) → Joint.Current P k
      (Joint.center P (signal i j _) ν.toMeasure (g K) k ξ) E.board.Q (δ/2)

theorem protect (ha : 0 ≤ a) (hr : Joint.Last.Room a (r.y/4))
    (hs : Joint.Last.Small R (unit i j ν R) m)
    (hm : ∀ k < K, ∀ ξ, f k ξ → Joint.Live.Margin P m k
      (Joint.center P (signal i j _) ν.toMeasure (g K) k ξ) E.board.Q δ) :
    H.Protected a z f := by
  obtain ⟨γ,c,C',hF⟩ := H.ordered
  intro k hk ξ h
  have hm' : 2 ≤ m := by have := E.many; have := last E; omega
  exact Joint.Last.current E.keep E.reg E.board.tame E.board.Λ hF H.hY H.small hm' hs
    H.layout.first H.layout.last ha hr hk
    (fun l hl => (le_trans (by norm_num) (h l hl).1.1))
    (fun l hl => hm l (hl.trans_lt hk) ξ (h l hl).2.2.2)
    (f := fixed 𝒯) (fun l hl => (h l hl.le).2.1)

theorem safe (h : H.Protected a z f) :
    E.Safe (H.act a z f) (δ/2) D := by
  refine ⟨fun k ξ hl => ?_,fun k ξ hl => ?_,fun k ξ hl => ?_,fun k ξ hl => ?_⟩
  · exact le_trans (by norm_num) (hl k le_rfl).2.1.1
  · exact h k (hl k le_rfl).1 ξ fun l h₁ => ⟨(hl l h₁).2.1,(hl l h₁).2.2.1⟩
  · exact ((hl k le_rfl).2.2.1.1 (hl k le_rfl).1).2.2
  · exact (hl k le_rfl).2.2.2

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
