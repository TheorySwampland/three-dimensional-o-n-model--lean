module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Price.Estimate

/-! The prediction price can be chosen before the short unit. Its
choice only changes the first admissible lattice radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Finset Network.Eliminate.Sample

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing} {Δ : ℝ}
    {u₁ v₁ u₂ v₂ R : ℝ} {κ : Type} [Fintype κ]
    {r : ℕ → ℕ} {z : ℕ → Spacing}

def weighted (z : Spacing) (c : Label u₁ v₁ →₀ ℝ) : Label u₁ v₁ →₀ ℝ where
  support := c.support
  toFun w := c w * z.val^w.val.length
  mem_support_toFun w := by
    rw [c.mem_support_toFun w]
    exact ⟨fun h => mul_ne_zero h (pow_ne_zero _ z.property.ne'),
      fun h he => h (by change c w = 0 at he; rw [he,zero_mul])⟩

theorem weighted_limit (hz : Tendsto (fun n => (z n).val) atTop (𝓝 1))
    (c : Label u₁ v₁ →₀ ℝ) (w : Label u₁ v₁) :
    Tendsto (fun n => weighted (z n) c w) atTop (𝓝 (c w)) := by
  simpa only [one_pow,mul_one] using! (hz.pow w.val.length).const_mul (c w)

theorem price (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hR : 0 < R) (hb : v₁ < R)
    (c : κ → Label u₁ v₁ →₀ ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {a : ℕ → Spacing} {r : ℕ → ℕ} {z : ℕ → Spacing}, Vanishing a →
      Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q) →
      Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R) →
      Tendsto (fun n => (z n).val) atTop (𝓝 1) →
      ∀ᶠ n in atTop, ∑ i, prediction
        (inner hν (a n) (r n) (weighted (z n) (c i))).val (r n) ≤ A := by
  choose D hD h using fun i (w : (c i).support) =>
    one_word hν hR hb w.val fun _ hθ => leg hν hS hp hQ hθ
  refine ⟨∑ i, ∑ w : (c i).support, (|c i w.val|+1) * D i w,
    sum_nonneg fun i _ => sum_nonneg fun w _ => mul_nonneg
      (add_nonneg (abs_nonneg _) zero_le_one) (hD i w),fun {a r z} ha hl hr hz => ?_⟩
  have hh : ∀ᶠ n in atTop, ∀ i, ∀ w : (c i).support,
      prediction (innerWord hν (a n) (r n) w.val.val).val (r n) ≤ D i w ∧
      |weighted (z n) (c i) w.val| ≤ |c i w.val|+1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun w => (h i w ha hl hr).and
      ((weighted_limit hz (c i) w.val).abs.eventually_le_const (lt_add_one _))
  filter_upwards [hh] with n hn
  refine sum_le_sum fun i _ => (coefficient_price hν (a n) (r n)
    (weighted (z n) (c i))).trans ?_
  exact sum_le_sum fun w _ => mul_le_mul (hn i w).2 (hn i w).1
    (prediction_nonneg _ _) (add_nonneg (abs_nonneg _) zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
