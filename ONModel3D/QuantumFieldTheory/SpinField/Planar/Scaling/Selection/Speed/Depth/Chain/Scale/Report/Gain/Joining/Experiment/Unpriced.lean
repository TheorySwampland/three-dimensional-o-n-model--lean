module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Collapse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pullback

/-! Flattening the original lower rows gives a concrete family member
and its full restart certificate. All later rules are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {z : Site} {P : Sensor B 0 ℓ}

open StatisticalMechanics

namespace Layout

def coercePattern {S T : Finset Site} (h : S = T) (η : Pattern 2 S) : Pattern 2 T :=
  h ▸ η

theorem coerce_measurable {S T : Finset Site} (h : S = T) :
    Measurable (coercePattern h) := by
  subst T
  exact measurable_id

theorem coerce_read {S T : Finset Site} (h : S = T) (σ : SpinConfiguration 2) :
    coercePattern h (read S σ) = read T σ := by
  subst T
  rfl

end Layout

namespace Rows

variable (v : Rows (L.grow (k+1)) B) (H : Word B m → Law B)

def original (v : Rows R B) (H : Word B m → Law B) (k : ℕ) : Rows R B :=
  {v with rule := fun i z => if i ≤ k then H else v.rule i z}

def top : Rows L B := (v.original H k).collapse L k H
  (Layout.coerce_measurable (L.region_eq _).symm)

theorem top_rule (i : ℕ) (z : Site) : (v.top H).rule i z = v.rule (k+1+i) z :=
  ite_eq_right (by omega : ¬k+1+i ≤ k)

theorem top_agrees (σ : SpinConfiguration 2) :
    Extends.Agrees L k H (v.top H) (v.original H k)
      (read L.region σ) (read (L.grow (k+1)).region σ) := by
  intro z d
  unfold top collapse
  simp only [Layout.coerce_read]

theorem top_copies : Copies (L.embedding k) (v.top H) (v.original H k) H :=
  ⟨fun _ _ => ite_eq_left (le_refl k),fun _ _ _ => rfl⟩

def extension (hl : L.Separate) : Restart (v.top H) H :=
  ⟨k,L.grow (k+1),v.original H k,L.embedding k,L.grow_separate hl _,v.top_copies H,
    v.top_agrees H⟩

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
