module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.District
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Report

/-! Translate the underlying spin sample only once. This brings
both the repeated reader and the physical observation domain back
to their original reference centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Recovery.Layer.Band (domain)
open StatisticalMechanics (move shift)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open scoped Classical

variable {A : Type} [Fintype A] {m g H L : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark}
local notation "Y" => shell m g H

open MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)

local notation "Spin" => SpinConfiguration 2
variable (P : Recovery.Letter.Sensor A 0 L) (a : Signal.Mark)

def pull (L : ℕ) (z : Site) : Spin → Spin := StatisticalMechanics.shift (-(center 0 L z))

theorem pull_preserves {μ : ProbabilityMeasure Spin} (hν : IsFreeBoundaryState betaChi μ)
    (L : ℕ) (z : Site) : MeasurePreserving (pull L z) μ.toMeasure μ.toMeasure :=
  (Threshold.state_of_free hν).stationary _

theorem pull_read (hr : Repeated L P.read) (z i : Site) (σ : Spin) :
    (reader P).read (pull L z σ) (z+i) = P.read σ i := by
  change P.read (pull L z σ) (z+i) = _
  rw [hr _ _,hr σ i]
  refine congrArg (fun τ => P.read τ 0) ?_
  funext k
  simp only [pull,StatisticalMechanics.shift,center,zero_add,smul_add,← add_assoc,neg_add_cancel,zero_add]

theorem pull_dom (L m g H h : ℕ) (k : Site) :
    -(center 0 L (hub m g H a))+k ∈ region 0 (combine (blocks m g H a) L) (box h) ↔
      k ∈ region 0 L (district m g H a h) := by
  rw [Block.mem_region,Recovery.Layer.Band.Tree.index_iff,Block.mem_region,district,
    ← Block.mem_ball,Block.ball,Block.mem_move_box,mem_box_norm,← Recovery.Layer.Band.Tree.combine_assoc]
  rw [add_comm (-(center 0 L (hub m g H a))) k,← sub_eq_add_neg]
  rfl

theorem pull_inside {f : Spin → ℝ}
    (hf : DependsOn f (region 0 L (district m g H a (H/2)) : Set Site)) :
    DependsOn (f ∘ pull L (hub m g H a))
      (region 0 (combine (blocks m g H a) L) (box (H/2)) : Set Site) :=
  fun _ _ h => hf (fun k hk => h _ ((pull_dom a L m g H _ k).mpr hk))

theorem pull_outside {E : Type} {f : Spin → E}
    (hf : DependsOn f (region 0 L (district m g H a H) : Set Site)ᶜ) :
    DependsOn (f ∘ pull L (hub m g H a))
      (region 0 (combine (blocks m g H a) L) (domain H) : Set Site)ᶜ := by
  intro σ τ h
  refine hf fun k hk => h _ (fun hv => hk ((pull_dom a L m g H H k).mp ?_))
  exact Block.mem_region.mpr (Critical.Cut.box_subset (Nat.sub_le H 4) (Block.mem_region.mp hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
