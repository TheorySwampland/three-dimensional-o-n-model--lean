module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cluster.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured
import Mathlib.Tactic.Linarith

/-! Physical prediction for arbitrary moving regions and a nonzero
cluster law from a compact white observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {D : Set (Point 2)} {A B : ℕ → Set Site} {b : ℕ → Cut}

/-- The magnetic unit may be extended away from the given sequence.
Both the compact approximation and the finite row use that same unit. -/
theorem of_noisy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hD : IsOpen D) (hA : Contains D a A) (hb : Block.Generates D μ b)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hs : Compression.Noisy ν D a A (Tests B)) :
    One A B ν S z a b := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  have hr : ∀ n, Charge.Regular (boxSum ν) (3/2+η) c⁻¹ n := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
    exact hg.regular hc
  obtain ⟨w,K,L,hK,hL,he,hw⟩ := Cluster.extension hν hS ha h hμ
  have hn := Block.Smooth.net_of_bound hD hν hS (z := w)
    (by linarith only [hη] : 1 ≤ 3/2+η) (inv_pos.mpr hc) hr hK (hw.mono fun _ ht => ht.1)
  have hp := Compression.of_regular hν ha hη (inv_pos.mpr hc) hr hL
    (z := w) (hw.mono fun _ ht => ht.2) hs
  have hl : Tendsto (fun i => law ν S w (a i)) atTop (𝓝 μ) := by
    refine h.congr' ?_
    filter_upwards [he] with i hi
    simp only [law, hi]
  intro d hd
  have hy (i Y) (hy : Tests B i Y) := And.intro hy.1 hy.2.1
  filter_upwards [Prediction.uniform hS (Ratio.tendsto_atBot_of_vanishing ha) hl hb hn hp hA hy hd]
    with j hj
  filter_upwards [hj, he] with i hi hi' Y hY hY' hB
  have hf : Strong.Mesh.field S w (a i) = Strong.Mesh.field S z (a i) := by
    funext σ
    rw [Strong.Mesh.field, Strong.Mesh.field, hi']
  simpa only [hf] using hi Y ⟨hY,hY',hB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
