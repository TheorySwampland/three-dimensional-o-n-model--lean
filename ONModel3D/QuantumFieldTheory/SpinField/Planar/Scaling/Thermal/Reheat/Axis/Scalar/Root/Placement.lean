module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Basic

/-! Move the microscopic test to the cell containing the tensor
insertion. The magnetic sites then approach the relative configuration
in the definition of the root readout. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Stress (position)
open scoped Topology

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing} {X : ℕ → Table}
  {F : Entries} {D : ℝ}

theorem Samples.placement (h : Samples b a z X F D) (ha : Vanishing a)
    {n : ℕ} (l : Fin n → Fin 2) {x : Point 2} {y : Config 2 n}
    (hi : Function.Injective (Fin.cons x y)) (i j : Fin 3) :
    Tendsto (fun k => entry (b k) (z k)
      (Contact.transport (Collision.cell (a k) x) (X k i j)) l (Collision.cell (a k) ∘ y))
      atTop (𝓝 (F n l y i j x)) := by
  let o (k : ℕ) := Collision.cell (a k) x
  let w (k : ℕ) := Collision.cell (a k) ∘ y
  let v (k : ℕ) (p : Fin n) := w k p - o k
  have hw : Tendsto (fun k => position (a k) ∘ w k) atTop (𝓝 y) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  have ho : Tendsto (fun k => position (a k) (o k)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun k => Collision.rounded_dist (a k) x) ha)
  have hv : Tendsto (fun k => position (a k) ∘ v k) atTop (𝓝 (relative y x)) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    refine ((tendsto_pi_nhds.mp hw p).sub ho).congr fun k => ?_
    exact (Stress.Fixed.Gap.Tower.position_pair (a k) (o k) (w k p)).symm
  refine (Reads.limit h.reads l hi i j hv).congr' ?_
  filter_upwards [h.tests] with k hk
  symm
  exact congrArg (fun r : ℝ => (z k).val ^ n * r)
    (Contact.transport_product (b k) (o k) (hk i j).continuous l (w k))

theorem Samples.pair (h : Samples b a z X F D) (ha : Vanishing a)
    {t : ℝ} (ht : 0 < t) {x : Point 2} (hx : x ≠ 0) (hy : x ≠ axisPoint t) (i j : Fin 3) :
    Tendsto (fun k => Contact.weight (b k) (a k) (z k)
      (Contact.transport (Collision.cell (a k) x) (X k i j)) t)
      atTop (𝓝 (pairTensor F t i j x)) := by
  have hi : Function.Injective (Fin.cons x (![0, axisPoint t] : Config 2 2)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, Matrix.injective_pair_iff_ne.mpr (axis_ne ht).symm⟩
    rintro ⟨p, hp⟩
    fin_cases p
    · exact hx (by simpa using hp.symm)
    · exact hy (by simpa using hp.symm)
  refine (h.placement ha (fun _ => 0) hi i j).congr fun k => ?_
  have hzero : Collision.cell (a k) (0 : Point 2) = 0 := by
    funext j
    simp [Collision.cell]
  simp only [entry, Contact.weight, Fin.prod_univ_two, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hzero, mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root
