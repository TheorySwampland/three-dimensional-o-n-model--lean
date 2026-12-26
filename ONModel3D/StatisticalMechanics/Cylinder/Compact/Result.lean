module

public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Uniform
public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Distance

/-! Sequential affinity comparison with all kinematic hypotheses
expressed on the original group elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact

open Filter
open Direction (column north)
open Restriction (H)
open scoped Topology

variable {N : ℕ+} {r : ℕ} {β ρ : ℝ}

variable {α : Type*} {l : Filter α} {L : α → ℕ+} {a : α → Rotor.Field N}
  {x : Rotor.Field N} {h : α → H N} {g : H N}

theorem tangent_sum (hL : Tendsto L l Shape.widths) (ha : Tendsto a l (𝓝 x)) (h : α → H N) :
    Tendsto (fun n => Real.sqrt (L n).val •
      ((column (Rotor.turn (L n) (a n) * (h n).val)).val - (north N).val))
      l (𝓝 (∑ i : Rotor.Axis N, x i • EuclideanSpace.single i.val (1:ℝ))) := by
  rw [← pack_eq]
  exact tangent hL ha h

theorem of_convergence
    (hi : ∀ (L : ℕ → ℕ+) (u : ℕ → GroupO N) (y : ∀ n, Square (L n))
      (x : Rotor.Field N) (g : H N) (τ : Momentum → ℂ),
      Tendsto L atTop Shape.widths → Tendsto u atTop (𝓝 g.val) →
      Tendsto (fun n => Real.sqrt (L n).val • ((column (u n)).val - (north N).val))
        atTop (𝓝 (Chart.pack (x, 0))) →
      (∀ k, Tendsto (fun n => Fock.translation (y n) k) atTop (𝓝 (τ k))) →
      Tendsto (fun n => (Affinity.I β r (u n) (y n) : ℂ))
        atTop (𝓝 (Local.factor ρ r x * Fock.partition r τ g))) :
    Input N β ρ r := by
  intro L a h y x g τ hL ha hh hτ
  exact hi L _ y x g τ hL (rotation hL ha hh) (tangent hL ha h) hτ

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact
end
