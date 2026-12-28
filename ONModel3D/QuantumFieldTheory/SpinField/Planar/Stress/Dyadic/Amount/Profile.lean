module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Mixed

/-!
# Refreshing one height field with all labels fixed

A refreshed table has the same positions, roots and cutoff as before.
The profile is left arbitrary for the local information estimate and
is specialized to the stationary height field for the moment bounds.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

open Height.Distance

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (ω : Sample) (k : Label) (a : Bool) (S : Finset Label) (i : ↥S)

def profileRow (x : Profile) : Grid.Table ↥S :=
  { N.row W ν r ω k S i with
    signal := (N.family W ν r ω k a S).signal x
    velocity := (N.family W ν r ω k a S).velocity x }

def layerRow (η : Height.Label) : Grid.Table ↥S :=
  N.profileRow W ν r ω k a S i (Height.level N.k N.D η)

theorem profile_plan (M : ℝ) : Grid.MeasurablePlan M (N.profileRow W ν r ω k a S i) := by
  exact ⟨fun _ => measurable_const, fun n q =>
    MeasurableSet.const (Grid.Included (N.row W ν r ω k S i) M n q),
    (N.family W ν r ω k a S).measurable_signal, (N.family W ν r ω k a S).measurable_velocity⟩

theorem layer_plan (M : ℝ) : Grid.MeasurablePlan M (N.layerRow W ν r ω k a S i) :=
  (N.profile_plan W ν r ω k a S i M).comp
    (g := Height.level N.k N.D) (Measurable.of_eval (Height.measurable_level N.k N.D))

theorem row_replaceHeight (η : Height.Label) :
    N.row W ν r (replaceHeight a ω η) k S i = N.layerRow W ν r ω k a S i η := by
  simp only [row,Grid.recenter,survey,N.point_replaceHeight,N.height_replaceHeight,
    rotation_replaceHeight]
  rfl

theorem cut_replaceHeight (η : Height.Label) :
    N.cut (replaceHeight a ω η) k = N.cut ω k := by
  ext j
  rw [N.mem_cut,N.mem_cut,N.point_replaceHeight,N.point_replaceHeight]

theorem focus_replaceHeight (η : Height.Label) :
    N.focus (replaceHeight a ω η) S i = N.focus ω S i := by
  rw [focus,N.cut_replaceHeight]
  rfl

variable {ν}

theorem layer_regular (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (η : Height.Label) :
    Grid.Regular ν r (rate N.k W) (budget N.k W) (N.layerRow W ν r ω k a S i η) := by
  rw [← N.row_replaceHeight]
  exact N.row_regular W hν hc r _ k S i

theorem layer_root_integrable (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) :
    Integrable (fun z : Height.Label × SpinConfiguration 2 =>
      Grid.root ν (N.depth k.1) p (N.layerRow W ν r ω k a S i z.1) z.2)
      (Height.law.toMeasure.prod ν.toMeasure) := by
  have hm := (N.layer_plan W ν r ω k a S i (N.depth k.1)).root ν p
  let C := Grid.cost (rate N.k W) (budget N.k W) (N.depth k.1) ↥S
    (Grid.powerPrice (rate N.k W) (budget N.k W) 1)
  have hC : 0 ≤ C := Grid.cost_nonneg (rate_pos W _) (budget_one W _) (N.depth_one _) _
    (Grid.powerPrice_nonneg (rate_pos W _) (budget_one W _) 1)
  have hh (η) := (N.layer_regular W r ω k a S i hν hc η).root_lp
    (rate_pos W _) (budget_one W _) (N.depth_one k.1) (p := 1) le_rfl (Or.inl rfl) p
  exact (Grid.joint_moment (F := fun η => Grid.root ν (N.depth k.1) p
    (N.layerRow W ν r ω k a S i η)) (π := Height.law.toMeasure) (μ := ν)
    (p := 1) le_rfl hC hm hh).1.integrable (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
