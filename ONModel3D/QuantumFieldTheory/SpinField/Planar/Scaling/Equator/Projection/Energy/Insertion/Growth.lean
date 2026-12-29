module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Interior.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Factorial.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Taylor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Factorial

/-! Subfactorial growth of ordered real-time magnetic words.
A common contour shifts every letter by one more unit of depth.
Transfer of the derivatives to the Gevrey factors controls the
Taylor remainder as the contour reaches the real boundary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Critical Critical.Interaction NonGaussian.Pairing Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open Equator.Rigid (Calibrated line)
open Equator.Magnetic (kernel)
open Thermal.Crossing.Coulomb (Chart)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {Δ : ℝ}

theorem growth (hm : Reconstructs Q M W) (hu : Calibrated Q Δ) (ha : 0 < line Q 1)
    (hw : WordBound Q) (hc : Chart (kernel Q)) (hlo : 1/2 < Δ) (hhi : Δ < 3/4) :
    Entire.Growth W (Gevrey.windows (5/4)) := by
  obtain ⟨A,hA,hF⟩ := Ordered.uniform hm hu ha hw hc hlo
  refine growth_of_bound hm ?_
  intro B hB
  obtain ⟨D,hD,hbound⟩ := factorial_bound hA hB hhi
  refine ⟨D,hD,?_⟩
  intro n hn l f hf hb g hg
  obtain ⟨F,hd,hl,hK⟩ := hF n hn l
  let k := ⌈(3:ℝ)*n/4⌉₊
  have hkn : (3:ℝ)*n/4 ≤ k := Nat.le_ceil _
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hak : Δ*n < k := by linarith only [hkn,mul_lt_mul_of_pos_right hhi hn']
  let G (x : Config 2 n) := ∏ i, f i (x i)
  obtain ⟨h₁,h₂⟩ := Interior.real_test f hf
  have hy := Ordered.forward n
  have hlim : Tendsto (Interior.reading F (steps n) G 0) (𝓝[>] 0) (𝓝 (W n l g)) := by
    refine (hl g _ hy).congr fun t => ?_
    simp only [Interior.reading,pow_zero,one_mul,jet,hg,G]
  refine (edge_bound (M := budget A B n) hk hak ?_ ?_ hlim).trans (hbound n hn)
  · exact fun j _ _ ht => Interior.reading_deriv hd hy h₁ h₂ j ht
  exact fun j _ t ht => Interior.reading_bound hA hB ht f hf hb (hK t ht) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
