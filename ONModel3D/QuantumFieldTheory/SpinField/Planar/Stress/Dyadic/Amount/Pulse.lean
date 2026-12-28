module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Side

/-! The local posterior loses at most half of the inner projection error in addition to the two white-panel information terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Block (innerRows outerRows centralBox distantBox width tile center)

theorem residualSplit {ν : Grid.Law} (hν : IsFreeBoundaryState betaChi ν) :
    ResidualSplit ν := by
  intro I _ N r ω b j A c L v J x hp hj hw hsmall hpos
  let W := Grid.Window.standard N.k N.hk
  let D := innerRows N ω c L v j A
  let R := outerRows N ω c L v j A
  let X := Cell.white N ν r ω b j D x
  let Y := Cell.white N ν r ω b j R x
  let G := Cell.both N ν r ω b j D R x
  let T := Block.kept N W ν r ω b j A x
  let μ := Block.law (center c L v) (5*width L)
  have hx : ∀ i, Continuous (X i) :=
    continuous_pointReading (Cell.site N r ω j D) (Cell.amp N ν r ω b j D x)
  have hy : ∀ i, Continuous (Y i) :=
    continuous_pointReading (Cell.site N r ω j R) (Cell.amp N ν r ω b j R x)
  have hg : ∀ i, Measurable (G i) := by
    unfold G Cell.both
    exact fun i => (continuous_pointReading _ _ i).measurable
  have hd : Disjoint D R := Block.disjoint_rows

  have hs := private_bound μ (Block.region c L J) (tile c L v) (Block.ring c L v)
    (centralBox c L v) (distantBox c L v) (T := T) hg hx hy
    (Cell.inner_depends hsmall) (Cell.outer_depends hp hsmall) (Cell.ring_distant c L v)
    (Cell.matrix N r ω j D) (Cell.matrix N r ω j R)
    (Cell.off_diagonal N r ω j D) (Cell.off_diagonal N r ω j R)
    (Cell.diagonal_le N r ω j D) (Cell.diagonal_le N r ω j R)
    (Cell.orthogonal N r ω j hd) (Equiv.sumProdDistrib _ _ _)
    (Cell.both_signal (N := N) (ν := ν) (ω := ω) (j := j) (x := x) (b := b) (A := D) R)
    (Cell.joined_kept c L v hw hpos)
  rw [Block.keptInfo,information_eq c L T _ v J (hp.local_window W ν x) hj]
  exact hs.trans (add_le_add (add_le_add le_rfl (hp.innerInfo_bound hν hj hpos))
    (hp.outerInfo_bound hν hj hpos))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
