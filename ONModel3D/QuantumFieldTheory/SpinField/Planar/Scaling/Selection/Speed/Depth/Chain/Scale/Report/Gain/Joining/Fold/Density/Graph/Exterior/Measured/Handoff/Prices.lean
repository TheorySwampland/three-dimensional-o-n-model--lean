module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Handoff.Assets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Handoff.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Current
import Mathlib.Tactic.Linarith

/-! Price all earlier crests and their inverses before setting the length of the newly inserted arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Filter Network WordJet Meet Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)
open Current.Price
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {k : ℕ} {A B H Z : ℝ}
open Meet.Resolvent (Sequence)
open QFTInfra.Foundation (Point radius)
variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Frame κ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)} {C : ℝ} {o : F.Tables} {α : Wide}

open Flow.Mark (Book Space)
open Reconcile.Dynamic (dual pairing)
open Reconcile.Endpoint (length)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ} (s : F.Solvable ι N r o V)
    {b : Book κ} {L L' : Space Direction →ₗ[Direction] Direction}
    {t₀ : F.Tone} {t j n M P Q m : ℕ} {x : X} {z y ξ : Point 2}
    {ν δ ε d D : ℝ} {a v : ℤ} {O : Multiset Flow.Mark.Leg → Prop}

open Flow.Joint.Density (bridgeMatrix)
variable {M' : ℕ}
variable {K : ℝ} {u : Flow.Family} {i : ι} {t₁ : F.Tone}

variable {T : ℕ}

theorem prices (he : F.ends = b.ends) (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))
    (hC : Control.Covers F C) (h₀ : Allowance s w M k α R p t n x A H Z M')
    (ht : 0 ≤ w t) (hn : k ≤ n)
    (h : Measure.Applied w b L o α R p t x k M' t₀ ε j y d B P)
    (hL : L 1 = 1) (hB : C*D ≤ B) (hQ : 2*length F ≤ P)
    (hK : 2 ≤ K) (hA : K ≤ A) (hD : A ≤ D) (hwide : C*K ≤ A)
    (ha : |(a:ℝ)| ≤ K) (hz : radius (z-Limb.origin t₀) ≤ exp D)
    (hT : (T:ℝ) ≤ K) (hclock : ∀ l < T, |((a+((F.long*l:ℕ):ℤ):ℤ):ℝ)| ≤ A) :
    Assets F b (Gram.localize L (z,F.tone a)) k T (2*H) := by
  have h₁ := (one_le_two.trans hK).trans hA
  have h₂ := zero_le_one.trans h₁
  have h₃ := hA.trans hD
  have h₄ : C*K ≤ Limb.Match.reserve F * A :=
    hwide.trans (le_mul_of_one_le_left h₂ (Limb.Match.reserve_one F))
  have hrec := Cost.record h hQ hL hf ht hn hC hB (hK.trans h₃)
    (ha.trans h₃) hz (hT.trans h₃)
  have hs := hC t₀ (Limb.origin t₀) K hK a ha (by
    rw [sub_self,Mobius.Table.radius_zero]; exact (Real.exp_pos _).le)
  refine assets he hf hp h₀.large (h₀.fee.trans h₀.small.2) hrec ?_ ?_ ?_
  · intro l hl i j
    rw [Cost.time]
    have hv := hclock l hl
    have hm := Cost.record h hQ hL hf ht hn hC hB (hK.trans h₃) (hv.trans hD) hz
      (show ((0:ℕ):ℝ) ≤ D by rw [Nat.cast_zero]; exact h₂.trans hD)
    have hpair := Cost.Recorded.pair he hf hm (pow_nonneg ht _)
    have hv' := hv.trans (le_mul_of_one_le_left h₂ (allowance_one F))
    exact (h₀.inverse _ hv' _ hpair i j).actual h₀.small.2
  · intro l hl i j
    exact h₀.reference a _ t₀ _ (((hs l ((Nat.cast_le.mpr hl).trans hT) i).2 j).mono h₄)
  intro l hl i
  exact h₀.reference a _ t₀ _ ((hs l ((Nat.cast_le.mpr hl.le).trans hT) i).1.mono h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
