module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Limit

/-! Pass to the limit on a fixed finite observation. Its probabilities in
the trial may vanish even when the limiting table is strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

variable {ι : Type} {l : Filter ι} {e : ι → Experiment B m} {K : ℕ → Word B m → Law B}

variable {V Z : Type} [Fintype V] [Fintype Z]

theorem mass_draws {X : Type} [Fintype X] (p : X → ℝ) (u : X → V) :
    Ports.Draws p (Trace.mass univ p u) u := by
  intro g
  rw [← sum_fiberwise univ u]
  refine sum_congr rfl fun y _ => ?_
  rw [Trace.mass,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

def Converges (l : Filter ι) (e : ι → Experiment B m) (u : ∀ j, (e j).State → V)
    (P : Law V) : Prop :=
  ∀ g : V → ℝ, (∀ y, g y ∈ Set.Icc 0 1) → Tendsto
    (fun j => ∑ w, (e j).mass w * g (u j w)) l (𝓝 (P.mean g))

variable {u : ∀ j, (e j).State → V} {P : Law V} {Q : Law Z}

theorem Converges.mass (h : Converges l e u P) (y : V) :
    Tendsto (fun j => Trace.mass univ (e j).mass (u j) y) l (𝓝 (P.mass y)) := by
  simpa only [Trace.mass,sum_filter,Law.mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    using h (fun z => if z = y then 1 else 0) (by intro z; split <;> simp)

theorem Converges.moving (h : Converges l e u P)
    {f : ι → V → ℝ} {g : V → ℝ} (hf : ∀ y, Tendsto (fun j => f j y) l (𝓝 (g y))) :
    Tendsto (fun j => ∑ w, (e j).mass w * f j (u j w)) l (𝓝 (P.mean g)) := by
  have he := tendsto_finsetSum univ fun y _ => (h.mass y).mul (hf y)
  exact he.congr fun j => (mass_draws (e j).mass (u j) (f j)).symm

theorem Converges.image (h : Converges l e u P) {φ : V → Z} (hφ : Balance.Image P Q φ) :
    Converges l e (fun j => φ ∘ u j) Q := by
  intro g hg
  rw [← hφ.mean]
  exact h _ (fun y => hg (φ y))

theorem Converges.deep [l.NeBot] {R : Ports V} {z : Site} {w n : ℕ} {D : ℝ}
    (h : Converges l e u P) (ha : ∀ᶠ j in l, ∃ U : Ports (e j).State,
      Deep (e j).mass U z w n D ∧ U.Projects R (u j)) :
    Deep P.mass R z w n D := by
  intro X Y Z _ f a g ht
  refine le_of_tendsto (Trace.cost_limit (q := fun j => Trace.mass univ (e j).mass (u j))
    (fun y _ => h.mass y) (fun y _ => P.positive y) f a g) ?_
  filter_upwards [ha] with j hj
  obtain ⟨U,hU,hπ⟩ := hj
  exact hU.project (mass_draws _ _) hπ f a g ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
