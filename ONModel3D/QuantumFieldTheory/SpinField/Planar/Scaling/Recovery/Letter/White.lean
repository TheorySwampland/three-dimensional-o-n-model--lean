module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Uniform

/-! # Local prediction with one white average per subcell

The common diameter threshold is chosen after the precision cap.
It works for every center, every pin pattern and every subdivision
inside the block, independently of the selected heights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

theorem estimate {ν : Grid.Law} {η K : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) K r)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ L : ℕ in atTop, ∀ {I : Type} [Fintype I] {c v : Site}
       {C : I → Finset Site} {A B : Finset I} {w : I → ℝ} {Y : Bool → Ramp.Panel},
       Test ν M d c L v C A B w Y → ∀ J ∈ Block.pinsets v,
       ∀ hs : ∀ u, Measurable (signal C w u),
       ENNReal.ofReal (Block.meanGap c L (signal C w) hs v J ^ 2) ≤
         2 * (ENNReal.ofReal ε + Block.Band.info ν c L v J false (Y false) +
           Block.Band.info ν c L v J true (Y true)) := by
  obtain ⟨d,hd,hd',hu⟩ := uniform hν ht hη hK hg hM hε
  refine ⟨d,hd,?_⟩
  filter_upwards [hu] with L hL
  intro I _ c v C A B w Y h J hJ hs
  refine (Block.meanGap_square c L (signal C w) hs v J).trans ?_
  exact mul_le_mul_right ((h.split_info hd' hJ hs).trans
    (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (hL h J hJ)) le_rfl) le_rfl)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
