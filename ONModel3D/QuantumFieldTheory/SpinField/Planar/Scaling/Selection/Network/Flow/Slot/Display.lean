module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Loop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Splice

/-! The local Laurent kernel observed along an analytic family has the finite renewal form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ Filter
open scoped Topology

namespace Room

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Placement F u) (o : F.Tables)
local notation "Z" => (ι → ℝ)
local notation "V" => (κ → ℝ)
local notation "W" => Mass F u
local notation "X" => Table.Map F.Tone

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem causal : Causal h.positive h.advance := Causal.of_sum h.summable.hasSum

/-- The renewal seen by a given input and external observation. -/
def display (x : Z → X) (I : Z → W) (O : Z → W →L[ℝ] ℝ) : Loop ι κ where
  gram z := atLevel 0 (ladders o η (x z))
  memory z := (∑' n, term F γ n) (ladders o η (x z))
  step j z := discount F γ j • atLevel (j+1) (ladders o η (x z))
  source z := Line.move 0 (outer h.fit.one h.upper η o (x z)) (h.positive (Line.atom (I z)))
  direct z := Line.move 0 (O z) ((1 + h.positive) (Line.atom (I z)))
  output z := (Line.move 0 (O z)).comp (h.positive.comp (Line.move 0 (p.column η)))
  edge j z := (O z).comp ((h.advance j).comp (p.column η))

variable (x : (ι → ℝ) → Table.Map F.Tone) (I : (ι → ℝ) → Mass F u) (O : (ι → ℝ) → Mass F u →L[ℝ] ℝ)

theorem display_operator (z : Z) :
    (h.display p o x I O).operator z = denominator F γ (ladders o η (x z)) := rfl

theorem display_past (z : Z) :
    Causal ((h.display p o x I O).memory z) (fun j => (h.display p o x I O).step j z) := by
  have hs := (ContinuousLinearMap.apply ℝ (Transfer κ) (ladders o η (x z))).hasSum
    (term_summable F h.radius.le h.small).hasSum
  refine Causal.of_sum (hs.congr_fun fun j => ?_)
  change Line.move ((j:ℤ)+1) (discount F γ j • _) = term F γ j _
  rw [map_smul]
  rfl

theorem display_send (z : Z) :
    Causal ((h.display p o x I O).output z) (fun j => (h.display p o x I O).edge j z) :=
  h.causal.splice (O z) (p.column η)

theorem display_solution (z : Z) :
    (h.display p o x I O).solution z =
      Line.move 0 (O z) (h.kernel p o (x z) (Line.atom (I z))) := by
  rw [kernel,_root_.add_apply,map_add]
  rfl

theorem display_zero (z : Z) :
    (h.display p o x I O).direct z 0 = O z (I z) := by
  change Line.move 0 (O z) ((1 + h.positive) (Line.atom (I z))) 0 = _
  rw [Line.move_apply,sub_zero,_root_.add_apply]
  change O z (Line.atom (I z) 0 + h.positive (Line.atom (I z)) 0) = _
  rw [h.causal.before _ le_rfl,add_zero,Line.atom_apply,ite_eq_left rfl]

theorem display_positive (z : Z) (n : ℕ) :
    (h.display p o x I O).direct z ((n:ℤ)+1) = O z (h.advance n (I z)) := by
  change Line.move 0 (O z) ((1 + h.positive) (Line.atom (I z))) _ = _
  rw [Line.move_apply,sub_zero,_root_.add_apply]
  change O z (Line.atom (I z) ((n:ℤ)+1) + h.positive (Line.atom (I z)) ((n:ℤ)+1)) = _
  rw [h.causal.single,Line.atom_apply,ite_eq_right (by omega),zero_add]

theorem display_source (z : Z) (n : ℕ) :
    (h.display p o x I O).source z ((n:ℤ)+1) =
      outer h.fit.one h.upper η o (x z) (h.advance n (I z)) := by
  change Line.move 0 (outer h.fit.one h.upper η o (x z))
    (h.positive (Line.atom (I z))) ((n:ℤ)+1) = _
  rw [Line.move_apply,sub_zero,h.causal.single]

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
