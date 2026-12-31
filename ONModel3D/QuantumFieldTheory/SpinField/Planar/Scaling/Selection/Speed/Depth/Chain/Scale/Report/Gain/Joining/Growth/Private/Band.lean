module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Ports

/-! Transfer a deep test through the whole exterior at once. In particular,
the exterior fine letters need not be readable from each individual cell. -/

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

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

variable {X Z : Type} [Fintype X] [Fintype Z]
    {p : X → ℝ} {q : Z → ℝ} {P : Ports X} {Q : Ports Z} {π : X → Z} {a c : ℕ} {z : Site}

structure Band (P : Ports X) (Q : Ports Z) (π : X → Z) (I V : Finset Site) : Prop where
  center : ∀ x y, (∀ u ∈ I, P.all u x y) → ∀ u ∈ I, Q.all u (π x) (π y)
  visible : ∀ x y, (∀ u ∈ V \ I, Q.visible u (π x) (π y)) → ∀ u ∈ V \ I, P.visible u x y
  kept : ∀ x y, (∀ u ∈ V \ I, P.kept u x y) → ∀ u ∈ V \ I, Q.kept u (π x) (π y)
  outside : ∀ x y, (∀ u ∉ V, P.all u x y) → ∀ u ∉ V, Q.all u (π x) (π y)

theorem through (h : Deep p P z a c E) (hd : Ports.Draws p q π)
    (hb : Band P Q π (Trace.window a z) (Trace.window c z)) :
    Deep q Q z a c E := by
  intro A Y Z _ f t g ht
  rw [← hd.cost]
  exact h _ _ _ ⟨fun x y hx => ht.center _ _ (hb.center x y hx),
    fun x y he => hb.visible x y (ht.visible _ _ he),
    fun x y hi hv => ht.short _ _ (hb.center x y hi) (hb.kept x y hv),
    fun x y he hv => ht.long _ _ he (hb.outside x y hv)⟩

variable {ι : Type} {l : Filter ι} [l.NeBot] {E₀ : ι → Experiment B m}
    {u : ∀ j, (E₀ j).State → Z} {M : Law Z}

theorem band_limit (h : Converges l E₀ u M) (ha : ∀ᶠ j in l, ∃ U : Ports (E₀ j).State,
    Deep (E₀ j).mass U z a c E ∧ Band U Q (u j) (Trace.window a z) (Trace.window c z)) :
    Deep M.mass Q z a c E := by
  intro A Y Z _ f t g ht
  refine le_of_tendsto (Trace.cost_limit (q := fun j => Trace.mass univ (E₀ j).mass (u j))
    (fun y _ => h.mass y) (fun y _ => M.positive y) f t g) ?_
  filter_upwards [ha] with j hj
  obtain ⟨U,hU,hπ⟩ := hj
  exact through hU (mass_draws _ _) hπ f t g ht

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
