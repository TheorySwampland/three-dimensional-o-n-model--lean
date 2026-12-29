module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Signed
public import UniqueCFT.Entropy.Pulse.RailSchedule

/-! Use the signed information of the physical rail family as the straight ledger. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Algebra
open Window.Pulse.Rail

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {G : ℝ → ℝ} {L h τ k : ℝ}

/-- Physical rail families are indexed by twice the radius. -/
def pair {a : ℝ} (ha : a = 2) (i : Pair L) : Rails.GuardedPair a L := by
  subst a
  exact i

theorem pair_mono {a : ℝ} (ha : a = 2) : Monotone (pair (L := L) ha) := by
  subst a
  exact monotone_id

theorem pair_reindex {a : ℝ} (ha : a = 2) (i : Rails.GuardedPair a L) :
    pair ha (reindex ha rfl i) = i := by
  subst a
  rfl

theorem pair_flat {a : ℝ} (ha : a = 2) (hp : 0 < a) (hL : 0 ≤ L) :
    pair ha (flat hL) = (⟨Rails.flat hp hL, Rails.guarded_flat hp hL⟩ : Rails.GuardedPair a L) := by
  subst a
  rfl

variable [TopologicalSpace.SeparableSpace H] (d : RailSchedule N Ω 1) (v : Vacuum Ω)

def railCost (i j : Pair L) : ℝ :=
  ((d.windows L).family v).cost (pair (mul_one 2) i) (pair (mul_one 2) j)

structure Quote (G : ℝ → ℝ) : Prop where
  positive : ∀ ρ, 0 ≤ G ρ
  bound : ∀ {L ρ s : ℝ} {i j : Pair L}, 0 < ρ → 0 < s →
    (∃ m : ℤ, ρ = 2 * 2 ^ m) → Clearance i j ρ s →
    railCost d v i j ≤ G ρ / (s * ρ) * area i j

def ledger (hq : Quote d v G) : Ledger G where
  cost := railCost d v
  nonneg := fun _ => ENNReal.toReal_nonneg
  add := fun {L _ _ _} hi hj => ((d.windows L).family v).cost_add v
    (pair_mono (mul_one 2) hi) (pair_mono (mul_one 2) hj)
  positive := hq.positive
  quote := hq.bound

theorem signed (hq : Quote d v G) (σ : Speed 1 h τ k) :
    (ledger d v hq).correction σ = (d.scale v σ).signed := by
  funext p
  by_cases hp : Path.Straight p
  · rw [Ledger.correction, Normalization.signed, dite_eq_left hp, dite_eq_left hp]
    let i := reindex (mul_one 2) rfl (σ.guardedPair hp)
    let j := flat i.val.length
    let r := (d.scale v σ).family (duration h p)
    have xi : pair (mul_one 2) i = (d.scale v σ).profile hp :=
      pair_reindex _ (σ.guardedPair hp)
    have xj : pair (mul_one 2) j = (d.scale v σ).reference (duration_nonneg σ.step.le p) :=
      pair_flat _ (mul_pos two_pos σ.radius) _
    rw [← xi,← xj]
    exact (r.signed_eq v (pair_mono (mul_one 2) (meet_right i j))
      (pair_mono (mul_one 2) (meet_left i j))).symm
  · simp only [Ledger.correction, Normalization.signed, dite_eq_right hp]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
