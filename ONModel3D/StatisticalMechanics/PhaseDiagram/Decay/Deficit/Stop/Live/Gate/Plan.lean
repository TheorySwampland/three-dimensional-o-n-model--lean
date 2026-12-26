module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Moment.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Gate.Test
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Flow.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Known

/-! An observation plan before choosing the common stopping rule. Its
static pair and triple are fixed. Its stopped gains and replies are those
of the actual protocol through the last executed report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}

/-- Fixed data of the low observations. -/
structure Plan (T : Walk μ K) (site : Fin K → ↥(slab s w R)) (m : ℕ) (τ : ℝ) where
  Q : ↥(slab s w R) → Ω → ℝ
  tame : ∀ x, Walk.Tame μ (Q x)
  γ : Fin K → Record K → ℝ
  v : Fin K → Record K → Ω → ℝ
  shift : ∀ k ξ, Walk.Tame μ (v k ξ)
  signal : ∀ k ξ ω, T.signal k ξ ω = γ k ξ * Q (site k) ω + v k ξ ω
  known : ∀ k : Fin K, Known k.val (γ k)
  gain : ∀ k ξ, γ k ξ ^ 2 ≤ τ/m
  nonneg : 0 ≤ τ
  small : τ ≤ 1
  step : ↥(slab s w R) × Fin m ≃ Fin K
  start : ↥(slab s w R) → Fin m → ℕ
  many : 0 < m
  label : ∀ x u, site (step (x,u)) = x
  count : ∀ x, Endpoint.count site x K ≤ m
  ordered : Cut.Ordered step Cut.slabHeight
  sweep : Low.Sweep step start
  short : ∀ x u, (step (x,u)).val < start x u + Fintype.card ↥(slab s w R)
  monotone : ∀ x y u, Cut.slabHeight x ≤ Cut.slabHeight y → start x u ≤ start y u
  before : ∀ x y u v, step (x,u) ≤ step (y,v) → start x u ≤ start y u
  Z₂ : ↥(slab s w R) → ↥(slab s w R) → ℝ
  Z₃ : ↥(slab s w R) → ↥(slab s w R) → ↥(slab s w R) → ℝ
  symmetric : ∀ x y, Z₂ x y = Z₂ y x
  swap : ∀ x y z, Z₃ x y z = Z₃ y x z
  last : ∀ x y z, Z₃ x y z = Z₃ x z y

namespace Plan

variable (D : Plan T site m τ) (S : Low.Stop T)

def finish := Low.finish D.step D.many

theorem active : Low.Active site D.step D.start D.finish :=
  Low.active_finish D.label D.count D.before D.many

theorem read (k : Fin K) : site k = (D.step.symm k).1 := by
  obtain ⟨⟨x,t⟩,rfl⟩ := D.step.surjective k
  rw [D.label,Equiv.symm_apply_apply]

def g (ξ : Record K) (k : Fin K) := Low.upTo (S.time ξ) k (D.γ k ξ)

theorem known_g (k : Fin K) : Known k.val (fun ξ => D.g S ξ k) := by
  intro ξ η h
  simp only [g,Low.upTo,S.known k.val ξ η h,D.known k ξ η h]

theorem g_sq (ξ : Record K) (k : Fin K) : D.g S ξ k ^ 2 ≤ (4*τ)/m := by
  have h₀ := D.nonneg
  by_cases hk : k.val < S.time ξ
  · rw [g,Low.upTo_of_lt hk]
    exact (D.gain k ξ).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · rw [g,Low.upTo_of_ge hk,zero_pow two_ne_zero]
    positivity

/-- The family at the stop, using exactly the shifted errors for the two
zero-field initial kernels. -/
def family : Low.ActiveFamily S.chance.tree site m where
  F := fun ξ => (S.path D.tame ξ).rebase D.Z₂ D.Z₃
  step := D.step
  start := D.start
  γ := D.g S
  δ₁ := fun ξ => Low.shiftOne (S.path D.tame ξ) D.Z₂ D.step (D.g S ξ) (S.first D.Q D.v ξ)
  δ₂ := fun ξ => Low.shiftTwo (S.path D.tame ξ) D.Z₃ D.step (D.g S ξ) (S.second D.Q D.v ξ)
  ε := S.chance.noise
  c := S.factor
  l := 4*τ
  N := Fintype.card ↥(slab s w R)
  law := (S.family D.tame D.step D.start D.sweep D.short D.shift
    (fun k ξ ω => by rw [D.signal,D.read]) D.nonneg D.gain).rebase
    D.symmetric D.swap D.last
  label := D.label
  count := D.count
  small := by linarith [D.small]
  known := D.known_g S
  same := fun ξ η => (Low.Flow.rebase_three_zero _ _ _).trans (Low.Flow.rebase_three_zero _ _ _).symm
  regular := S.chance.tree_regular
  noise := S.chance.is_noise

theorem time (ξ : Record K) : ((D.family S).F ξ).τ = S.time ξ := rfl

theorem first_pair (ξ : Record K) : ((D.family S).F ξ).two 0 = D.Z₂ :=
  Low.Flow.rebase_two_zero _ _ _

theorem first_triple (ξ : Record K) : ((D.family S).F ξ).three 0 = D.Z₃ :=
  Low.Flow.rebase_three_zero _ _ _

end Plan

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
