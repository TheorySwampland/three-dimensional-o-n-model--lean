module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Result

/-! One protocol at fixed geometry. The scalar tests and the arbitrary response share the kept walk. -/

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

/-- Uniform estimates available before the stopped-law tests are chosen. -/
structure Run (r : Rate) (E : Setup 𝒯 g m (r.y/4)) (F : Factor A C p) (δ D τ : ℝ) where
  fit : Fits F r L
  moment : 2 ≤ p
  positive : 0 < τ
  small : τ ≤ 1
  scale : 1 ≤ unit i j ν R
  step : ↥(slab s w R) × Fin m ≃ Fin K
  ordered : ∃ γ c C', Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C'
  count : K ≤ m^2
  depth : ℕ
  layout : Layout E.board.Λ J depth δ
  exponent : ℝ
  cover : ∃ e, Cover 𝒯 exponent e
  opening : ℝ
  initial : opening ≤ 10*r.k
  warm : Warm E.board.T E.board.Q P.site (fun x => (x.val 0).toNat)
    m J L R A (r.y/4) δ opening (Mark.label s w)
  cheap : Slice.Cheap L A exponent D (r.x^2)
  edge : Slice.Small R J L m exponent r.y δ (r.x^2)
  mixed : One.Tiny J L R m A r.y δ r.x

variable {r : Rate} {F : Factor A C p} {E : Setup 𝒯 g m (r.y/4)}

namespace Run

variable (H : Run r E F δ D τ) (S : Low.Stop E.board.T)

include H in
theorem hY : 0 < unit i j ν R := zero_lt_one.trans_le H.scale

include H in
theorem hp : 0 < p := zero_lt_two.trans_le H.moment

abbrev Λ := One.atRadius E.board.Λ H.fit.positive

/-- The scalar observation of one. -/
abbrev scalar : One.Column S ↥(slab s w R) :=
  One.observe E.keep E.reg S E.two E.ne H.hY (Walk.Tame.const 1) (by simp)

/-- The scalar test at the beginning of a report. -/
abbrev inside := Four.inside E.board.T E.board.Q P.site m J H.Λ δ r.u

/-- Thresholds evaluated on the stopped record. -/
abbrev tests := Four.tests (H.scalar S) m J H.Λ H.hp δ H.fit.base

theorem known (k : ℕ) : Known k (H.inside k) := Four.inside_known _ _ _ _ _ _ _ _ k

theorem reach (ξ : Record K) (h : ¬ H.inside (S.time ξ) ξ) :
    ∃ U, (H.tests S).level U ≤ (H.tests S).X U ξ :=
  Four.reach (B := H.scalar S) (Λ := H.Λ) (J := J) (m := m) (δ := δ) H.hp H.fit.base rfl h

theorem cost (he : 0 ≤ r.ε) (hd : 4 ≤ δ*p) : (H.tests S).cost r.ε ≤ 3 * r.ε^p :=
  Four.cost (B := H.scalar S) (Λ := H.Λ) (J := J) (m := m) H.hp H.fit.base he hd

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
