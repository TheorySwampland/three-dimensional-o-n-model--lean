module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Dual
import Mathlib.Tactic.Linarith

/-! Pay for the displacement of the old reader only in the observation window. The analytic bounds on the same diagram at its own origin do not depend on that displacement. -/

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

theorem radius_bound {u p z : Point 2} (h : 1 ≤ D) (hd : A ≤ D)
    (hz : radius (z-p) ≤ exp D) (hu : radius u ≤ exp A) :
    radius (z+u-p) ≤ exp (2*D) := by
  have hm : (2:ℝ) ≤ exp D := le_trans (by linarith only [h]) (Real.add_one_le_exp D)
  have ht := Flow.Room.triangle (z+u) z p
  rw [add_sub_cancel_left] at ht
  rw [two_mul D,Real.exp_add]
  exact ht.trans ((add_le_add (hu.trans (Real.exp_le_exp.mpr hd)) hz).trans
    ((two_mul _).ge.trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem shifted_scope (h : 1 ≤ D) (hd : A ≤ D)
    (hz : radius (z-Limb.origin t₀) ≤ exp D)
    (hu : Measure.Scope t₀ t₁ (Limb.origin t₀) a u A) :
    Measure.Scope t₀ t₁ z a u (2*D) := by
  have hh : A ≤ 2*D := by linarith only [hd,h]
  refine ⟨hu.label,hu.size.trans hh,hu.clock.trans hh,radius_bound h hd hz ?_⟩
  simpa only [add_sub_cancel_left] using hu.center

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem soften (hw : w t ∈ Set.Icc (0:ℝ) 1) (hm : M ≤ M')
    (h : Measure.Applied w b L o α R p t x k M' t₀ ε j y d B P) :
    Measure.Applied w b L o α R p t x k M t₀ ε j y d B P := by
  have hh := pow_le_pow_of_le_one hw.1 hw.2 hm
  constructor
  · intro v t' ht
    obtain ⟨L',ha,he⟩ := h.ordinary v t' ht
    exact ⟨L',ha,fun n hn => le_trans (he n hn) hh⟩
  intro v t' z a ht
  obtain ⟨L',ha,he⟩ := h.moved v t' z a ht
  exact ⟨L',ha,fun n hn => le_trans (he n hn) hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
