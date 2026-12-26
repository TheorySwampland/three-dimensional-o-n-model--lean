module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Input

/-! Inputs to the scalar estimates on the stopped tree, before using the low-order tests. -/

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

include H

theorem gain (k : Fin K) (ξ : Record K) : γ k ξ ^2 ≤ τ/m := by
  obtain ⟨_,_,_,hf⟩ := H.ordered
  exact One.rate_le hf H.hY k ξ

theorem rate (k : Fin K) (ξ : Record K) : γ k ξ ^2 ≤ 1/m :=
  (H.gain k ξ).trans (div_le_div_of_nonneg_right H.small (Nat.cast_nonneg m))

theorem count_le (x : ↥(slab s w R)) : Endpoint.count P.site x K ≤ m := by
  obtain ⟨_,_,_,hf⟩ := H.ordered
  exact (count_faces hf.site x).le

theorem ahead : Four.Ahead P.site m H.Λ := by
  obtain ⟨_,_,_,hf⟩ := H.ordered
  intro k x e he hx a
  exact Int.toNat_le_toNat (Slice.ahead hf he hx a)

omit H [Fintype I] in
theorem last (E : Setup 𝒯 g m (r.y/4)) : 4 ≤ J :=
  le_trans (by decide : 4 ≤ 10) (E.first.trans E.trunc)

omit H [Fintype I] in
theorem horizon (E : Setup 𝒯 g m (r.y/4)) : J ≤ 2*m := by have := E.many; omega

omit H [Fintype I] in
theorem phases (E : Setup 𝒯 g m (r.y/4)) : 0 < m := by
  have := last E
  have := E.many
  omega

/-- Each of these follows from the pre-step tests, the provisional scalar and matrix
prices and the exterior budget on the same record. -/
structure Prior (H : Run r E F δ D τ) (S : Low.Stop E.board.T) (b : ℝ) : Prop where
  bound : 1 ≤ b
  scalar : Four.Bound (H.scalar S) m J H.Λ p δ b r.u
  majorants : Joint.Majorants S E.board.Q P.site m J E.board.Λ p δ b C
  budget : (H.scalar S).Budget r.E
  shift : ∀ ξ, ∑ k, S.shiftSize v k ξ ^2 ≤ 2
  fence : ∀ ξ, ∀ l < S.time ξ, Fence 𝒯 E.keep E.reg D (r.y/4) l ξ

theorem heat (h : H.Prior S b) (U : Mark R) :
    Joint.One S.chance.tree p δ b (r.heat τ) U (fun ξ =>
      Schatten.norm 2 (Lift.sheet P.site m (U.label s w) (Four.thermal S E.board.Q P.site γ ξ))) :=
  h.scalar.exposed H.ahead H.layout.first (last E) H.count_le (horizon E) H.positive.le H.gain U

theorem sheet (h : H.Prior S b) (U : Mark R) :
    Joint.One S.chance.tree p δ b (r.sheet C τ) U (fun ξ =>
      Schatten.norm 2 (Lift.sheet P.site m (U.label s w) (S.reported E.board.Q 3 ξ))) :=
  Four.sheet_bound (B := B₀) (by linarith [H.moment]) h.majorants H.layout H.fit.energy
    h.budget (H.heat h) U

theorem replies (h : H.Prior S b) :
    Joint.Replies S E.board.Q P.site m γ v p δ b (r.third τ) r.x :=
  Four.replies (B := B₀) (by linarith [H.moment]) (zero_le_one.trans h.bound)
    h.majorants H.layout H.fit.energy h.budget (H.heat h) (by linarith [H.fit.shift])
    (H.fit.thermal τ) (H.fit.price_sheet τ)

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
