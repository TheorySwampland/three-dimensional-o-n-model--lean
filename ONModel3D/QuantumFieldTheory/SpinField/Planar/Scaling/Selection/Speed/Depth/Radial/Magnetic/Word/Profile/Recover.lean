module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Word

/-! Both endpoint comparisons on the measured panel supply
exactly the subproduct and restoration fields for the moving
word, including its graded zeroth term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open scoped Classical

namespace Panel

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Panel A) (g : T.Test → X → Direction) (u : T.Test → ℝ)
    (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hu : T.Positive u)
    (x : X)

local notation "W" => T.ordinary g u hg hq hu
local notation "Q" => base ∘ g

variable {z : ℝ} {J : ℕ} {B K c : ℝ}

structure Restores (z : ℝ) (J : ℕ) (B K c : ℝ) : Prop where
  subword : Subword T.atoms (fun o => u (T.joint o)) T.legs (T.score u) (2*B)
  total : |T.total u - z| ≤ (2*B*(1+K))^T.legs.card * Real.exp (-c*J)

theorem restored (h : T.Restores u z J B K c) :
    Meet.Marker.Restored ((W).table x) z J B K c := by
  constructor
  · change Subword T.atoms (fun o => u (T.joint o)) T.legs
      (fun o i => (((W).table x).leg o i).F) _
    simp only [end_score]
    exact h.subword
  rw [end_total]
  exact h.total

theorem actual_restored (h : T.Restores Q z J B K c) :
    Meet.Marker.Restored ((W).table x).actual z J B K c := by
  constructor
  · change Subword T.atoms (fun o => Q (T.joint o)) T.legs
      (fun o i => coeff 0 (((W).table x).leg o i).f) _
    simp only [start_score]
    exact h.subword
  rw [start_total]
  exact h.total

include hg hq in
theorem zero_value (o : T.Ω) (i : T.I) :
    coeff 0 (T.leg g o i x) = T.score Q o i :=
  T.start_score g Q hg hq hq x o i

include hg hq in
theorem measured (h : T.Restores Q z J B K c) :
    |coeff 0 (T.series g x) - z| ≤
      (2*B*(1+K))^T.legs.card * Real.exp (-c*J) := by
  rw [← T.ordinary_eq g Q hg hq hq,Arm.Ordinary.term]
  exact Table.actual_recovery (T.actual_restored g Q hg hq hq x h)

theorem slot (z B : ℝ) :
    (Meet.Graph.magnetic ((W).table x) z B).series = T.series g x := by
  change PowerSeries.mk ((W).table x).term = _
  rw [← Arm.Ordinary.term_eq,T.ordinary_eq]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
