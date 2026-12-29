module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Product

/-! Repeating the factors in the square-integrable product estimates
gives eighth moments of magnetic monomials. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Filter MeasureTheory
open scoped ENNReal Topology

private theorem memLp_of_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (hs : MemLp (fun w => f w ^ 2) (p / 2) μ) : MemLp f p μ := by
  apply (memLp_norm_rpow_iff (q := 2) hf (by norm_num) (by simp)).mp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs

private theorem memLp_eight_of_square_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (h : MemLp f 2 μ)
    (hs : MemLp (fun w => (f w ^ 2) ^ 2) 2 μ) : MemLp f 8 μ := by
  have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  have h84 : (8 : ℝ≥0∞) / 2 = 4 := by
    rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  have h₄ : MemLp (fun w => f w ^ 2) 4 μ := by
    apply memLp_of_square (f := fun w => f w ^ 2) (h.aestronglyMeasurable.pow 2)
    simpa only [h42] using hs
  apply memLp_of_square h.aestronglyMeasurable
  simpa only [h84] using h₄

open Critical Collision NonGaussian Margin
open Probe (Letter Traces)
open Selection.Letter.Packet.Field.Annulus (move)
open FirstZero (RegularLaw)

theorem spin_product_memLp_eight {Q : FieldLaw 2} (hQ : RegularLaw Q)
    {k : ℕ} (f : Fin k → SpinTest 2) : MemLp (fun w => ∏ i, w (f i)) 8 Q.toMeasure := by
  let f₂ := Fin.append f f
  apply memLp_eight_of_square_square (Stress.Shear.Net.Law.memLp_product hQ.products f)
  simpa only [f₂, Fin.prod_univ_add, Fin.append_left, Fin.append_right, ← pow_two] using
    Stress.Shear.Net.Law.memLp_product hQ.products (Fin.append f₂ f₂)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {z : Spacing → Spacing} {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0:ℝ), line Q s ≤ line Q 1 * s ^ (-q))

include hν hS ha hl hp hQ hq h₂ hy hd

theorem product_memLp_eight (T : Traces hm) {k : ℕ} (b : Fin k → Letter) (s : Fin k → ℝ) :
    MemLp (fun w => ∏ i, T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w)) 8 Q.toMeasure := by
  let b₂ := Fin.append b b
  let s₂ := Fin.append s s
  apply memLp_eight_of_square_square (product_memLp hν hS ha hl hp hQ hm hq h₂ hy hd T b s)
  simpa only [b₂, s₂, Fin.prod_univ_add, Fin.append_left, Fin.append_right, ← pow_two] using
    product_memLp hν hS ha hl hp hQ hm hq h₂ hy hd T (Fin.append b₂ b₂) (Fin.append s₂ s₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
