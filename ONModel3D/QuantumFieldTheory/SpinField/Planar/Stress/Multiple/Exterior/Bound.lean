module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior.Represent

/-!
# Uniform control of a moving pair with finitely many spectators

All positive spectator widths and all centers are held fixed while
the active width varies. The exterior cost is polynomial in the
inverse minimal separation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Stress.Geometry Insertion Insertion.Radial

open Fixed.Shell.Visitor (labels)
open Difference (MagneticSpace)

variable {B δ t : ℝ} {k m n : ℕ} {o : Point 2} {x : Config 2 k}
    {y : Config 2 m} {D : Tensor} {w : Fin k → ℝ} {f : ℝ → ℝ}

theorem scale_small (ha : 0 < a) (ht : t ≤ 2*a) : (4*a)⁻¹ * t < 1 := by
  rw [inv_mul_lt_iff₀ (by positivity : 0 < 4*a)]
  linarith

theorem active_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : a ≤ 1)
    (hs : SpacingData a δ x y) (ho : Apart a o x y)
    (hw : ∀ i, w i ∈ Set.Icc δ (2*a)) (B : ℝ) (D : Tensor)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) :
    Represented K Δ B D a δ (total (4*a)⁻¹ Δ B k A m)
      (7*k + 2*m) (active K Δ B D o A x w l y) := by
  have ha' := hs.positive.trans_le hs.small
  have hq : 0 < (4*a)⁻¹ := by positivity
  have hc := magneticExtension_conformal hν hS h
  have hd := hs.small.trans ha
  induction k generalizing m with
  | zero =>
    rw [total, Nat.mul_zero, Nat.zero_add]
    refine ⟨Expansion.measure (magneticExtension K) Δ l (4*a)⁻¹ o y,
      measure_rate hν hS h hq l hs.points hs.positive hd (ho.spaced hs)
        (ho.exterior ha'), ?_⟩
    intro t ht ht'
    rw [active_zero]
    exact Expansion.measure_probe hc hq ht (scale_small ha' ht') D B l
      (hs.points.injective hs.positive) (Wick.exterior hq (ho.exterior ha'))
  | succ k ih =>
    let f (v : Index) := active K Δ B D o (Fin.tail A) (Fin.tail x) (Fin.tail w)
      (labels l v) (pair (w 0) (x 0,y) v)
    have hf (v : Index) : Represented K Δ B D a δ
        (total (4*a)⁻¹ Δ B k (Fin.tail A) (m+2)) (7*k+2*(m+2)) (f v) :=
      ih (hs.step (hw 0).1 (hw 0).2 v)
        (ho.step (hs.positive.trans_le (hw 0).1) (hw 0).2 v)
        (fun i => hw i.succ) (Fin.tail A) (labels l v)
    rw [total,show 7*(k+1)+2*m = 3+(7*k+2*(m+2)) by omega]
    refine (Represented.combine (by linarith [h.lower] : 0 ≤ Δ) (by linarith [h.upper])
      hs.positive hd (hw 0).1 (A 0) hf).congr ?_
    exact fun _ ht ht' => active_step hc hs ho hw B D A l ht ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior
end
