module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Successor
import Mathlib.Tactic.Positivity

/-! A smaller concentric reading controls the direct conditional projection on a thicker outer ring, for any displaced center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Restore.Terminal (point_mem)
open Wedge (tolerance)
open Exchange.Cost (Rate)
open Relay.Layout (Placed domain)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m L N j d a k B n : ℕ}
    {K : Channel (width m) A} {p : Site} {t : Rate k}
    {α C ε γ η M Z H χ : ℝ}
    {Q : Model (↥(domain m j) → A)} {hc : Meet.Mixing.Interior K}

local notation "D₀" => (TreeJet.Layout.outer m (j^N) a p : Set Site)
local notation "D₁" => (TreeJet.Layout.outer m (j^N) d p : Set Site)

variable [Nonempty A] (h : Placed m N j d p) (g : Placed m N j a p)

local notation "T₀" => g.sample hc
local notation "T₁" => h.sample hc
local notation "V" => Expense.pointKernel A (Subtype.mk p (point_mem h))

set_option maxHeartbeats 1700000 in
theorem placed (b : Positive.Budget t j C M ε χ) (ha : 4*a ≤ d)
    (hB : TreeJet.Layout.budget m N ≤ B)
    (ht : Transferable K B j k (t.s j) (tolerance k) (t.τ j) Q)
    (hs : StableLaw K B j k (t.s j) (tolerance k) (t.τ j) Q)
    {u : A → Direction} {v : Entry.Output A (TreeJet.Layout.report m (j^N) a p) → Direction}
    (hY : TreeJet.Pair Q k (t.s j) D₀ (fun x => u (x ⟨p,point_mem h⟩)) (report T₀ v)
      (t.M j) (t.η j))
    (hu : ∀ i, testNorm k (t.s j) (u i) ≤ t.M j)
    (hv : ∀ i, testNorm k (t.s j) (v i) ≤ t.B j)
    (h₀ : ∀ o, |Q.average T₁ V (fun i => coeff 0 (u i)) o| ≤ C) :
    let f := Positive.reading Q T₁ V k (t.s j) (tolerance k) (t.B j) u
    Positive.Leg Q T₁ V D₁ k 1 (exp ((t.cap+2)*j)) (exp (-M*j)) u f ∧
      ∀ o, testNorm k (t.s j) (f o) ≤ 6*t.B j := by
  have he : (T₁).Uses D₀ᶜ := (h.annular hc).uses.mono
    fun _ hx hy => hx.2 (g.hidden h ha hy)
  have hj : j ≤ B*j := Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hB; omega)
  have hf := hs hj ((h.sensor hc).bundle.sensed.widen (Entry.cost_le hB h.large))
  have hu' : report V u = fun x : ↥(domain m j) → A => u (x ⟨p,point_mem h⟩) := funext (Expense.point_report _ _)
  rw [← hu'] at hY
  exact read b hY he (Positive.bundle_test h hc hB ht (g.previous h hc ha)).self hf
    (Positive.point_test h hc hB ht) hu hv h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
