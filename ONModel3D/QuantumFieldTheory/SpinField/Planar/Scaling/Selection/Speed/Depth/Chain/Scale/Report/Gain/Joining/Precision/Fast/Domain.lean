module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Recurrence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Propagate the bound directly over the finite support
catalogue at each depth. The catalogues can change arbitrarily
with the depth, with common constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

open Finset
open Acceleration.Register (Cluster Packet size output title constant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n d : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset (Finset (Finset Site))}

open Acceleration.Cluster (Budget price)
open Translation.Packet (choices)

variable {A E : Finset Site → Type} [∀ X, Fintype (A X)]
    [∀ X, NormedAddCommGroup (E X)]
    {D₀ D₁ : Finset (Finset Site)} {r L Z P K δ : ℝ}
    {f g : ∀ X, A X → E X}

def On (q : ℝ) (D : Finset (Finset Site)) (f : ∀ X, A X → E X) (t : ℝ) :=
  ∀ X ∈ D, weighted q X (f X) ≤ t

theorem On.mono (h : On q D₀ f t) (ht : t ≤ δ) : On q D₀ f δ :=
  fun X hx => (h X hx).trans ht

structure Transfer (m : ℕ) (H C r L q δ Z : ℝ) (D₀ D₁ : Finset (Finset Site))
    (f g : ∀ X, A X → E X) : Prop where
  bound : ∀ t, 0 ≤ t → t ≤ δ → On q D₀ f t → ∀ Y ∈ D₁,
    ∃ a : A Y → E Y, ∃ u : Finset (Finset Site) → A Y → E Y,
      g Y = a + ∑ D ∈ choices m H D₀ Y, u D ∧
      (Y.card ≠ 1 → a = 0) ∧
      (Y.card = 1 → Activity.size a ≤ r/4*t + L*Z) ∧
      ∀ D ∈ choices m H D₀ Y, Activity.size (u D) ≤
        Acceleration.Cluster.price q C (size D) D.card * t^(order D)

theorem Transfer.next (h : Transfer m H C r L q δ Z D₀ D₁ f g)
    (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (hb : Budget (constant m H) C (r/4) q) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hδ : δ ≤ (q^6)⁻¹) (ht : 0 ≤ t) (hs : t ≤ δ) (hf : On q D₀ f t) :
    On q D₁ g (r/2*t + L*Z) := by
  intro Y hy
  obtain ⟨a,u,he,ha,hb',hu⟩ := h.bound t ht hs hf Y hy
  rw [he]
  exact step hH hm hb ht (small_cost hb.one (hs.trans hδ)) hL hZ a ha hb' u hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
