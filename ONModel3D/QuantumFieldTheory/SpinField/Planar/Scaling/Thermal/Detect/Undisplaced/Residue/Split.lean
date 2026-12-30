module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Sides
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Redraw

/-! The information of the kept table splits into two shells and a defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

section

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Posterior.Precision

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

theorem base_joint :
    (Block.dataLaw β c L v I).map (Prod.map Prod.fst id ∘ Pulse.observe c L S v J) =
      (Block.dataLaw β c L v I).map (Prod.fst ∘ known c L S v J) ⊗ₘ base β c L S hS v J := by
  have ht := posterior_pin (Block.law β (Block.center c L v) (5 * Block.width L))
    (LayerBridge.Exterior.continuous_read (Block.region c L J)).measurable
    (LayerBridge.Exterior.continuous_read (Block.tile c L v)).measurable hS (base β c L S hS v J)
    (fun e y => base_apply c L S hS v J (e,y))
  have he : Precision.report S = output S := funext fun p => funext fun i => report_apply S p i
  rw [he] at ht
  exact ht

theorem information_eq (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v) :
    Block.information β c L S hS v J =
      trueInfo (Block.law β (Block.center c L v) (5 * Block.width L)) (Block.region c L J)
        (Block.tile c L v) (Block.ring c L v) S := by
  rw [compressed c L S hS v J hlocal hj,law_eq c L S hS v J hlocal hj]
  symm
  apply excess_eq
  rw [Measure.map_map (measurable_fst.prodMap measurable_id)
    (measurable_capture _ _ _ hS),Measure.fst,
    Measure.map_map measurable_fst (measurable_capture _ _ _ hS),
    Measure.map_map measurable_fst (measurable_fst.comp (measurable_capture _ _ _ hS))]
  exact base_joint c L S hS v J

end

section

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I K W : Type} [Fintype I] [Fintype K] [MeasurableSpace W]

end

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Block (innerRows outerRows centralBox distantBox width tile center)

theorem residualSplit {ν : Grid.Law} (hν : Row β ν) :
    ResidualSplit β ν := by
  intro I _ N r ω b j A c L v J x hp hj hw hsmall hpos
  let W := Grid.Window.standard N.k N.hk
  let D := Block.innerRows N ω c L v j A
  let R := Block.outerRows N ω c L v j A
  let X := Cell.white N ν r ω b j D x
  let Y := Cell.white N ν r ω b j R x
  let G := Cell.both N ν r ω b j D R x
  let T := Block.kept N W ν r ω b j A x
  let μ := Block.law β (Block.center c L v) (5*Block.width L)
  have hx : ∀ i, Continuous (X i) :=
    continuous_pointReading (Cell.site N r ω j D) (Cell.amp N ν r ω b j D x)
  have hy : ∀ i, Continuous (Y i) :=
    continuous_pointReading (Cell.site N r ω j R) (Cell.amp N ν r ω b j R x)
  have hg : ∀ i, Measurable (G i) := by
    unfold G Cell.both
    exact fun i => (continuous_pointReading _ _ i).measurable
  have hd : Disjoint D R := Block.disjoint_rows

  have hs := private_bound μ (Block.region c L J) (Block.tile c L v) (Block.ring c L v)
    (Block.centralBox c L v) (Block.distantBox c L v) (T := T) hg hx hy
    (Cell.inner_depends hsmall) (Cell.outer_depends hp hsmall) (Cell.ring_distant c L v)
    (Cell.matrix N r ω j D) (Cell.matrix N r ω j R)
    (Cell.off_diagonal N r ω j D) (Cell.off_diagonal N r ω j R)
    (Cell.diagonal_le N r ω j D) (Cell.diagonal_le N r ω j R)
    (Cell.orthogonal N r ω j hd) (Equiv.sumProdDistrib _ _ _)
    (Cell.both_signal (N := N) (ν := ν) (ω := ω) (j := j) (x := x) (b := b) (A := D) R)
    (Cell.joined_kept c L v hw hpos)
  rw [Block.keptInfo,information_eq c L T _ v J (hp.local_window W ν x) hj]
  exact hs.trans (add_le_add (add_le_add le_rfl ((Block.Panel.innerInfo_bound hp) hν hj hpos))
    ((Block.Panel.outerInfo_bound hp) hν hj hpos))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse
end
