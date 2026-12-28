module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Entry

/-!
# Finite lattice readings of the heat moments

For any two preparations and any nonnegative integer time, the
formula uses two calibration pairs and at most one extra separated
word for each pair of terms in the two raw expansions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Stress.Insertion.Radial (Raw Word lin energy)
open Stress (magneticExtension)
open Critical.Interaction
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (line)
open QFTInfra.Foundation

variable {R : SiteWord → ℝ}

abbrev Row := Spin.Test →₀ ℝ

def readingAt (R : SiteWord → ℝ) (n : ℕ) (u v : Row) : ℝ :=
  ∑ b ∈ (words v).support, ∑ a ∈ (words u).support, words v b * (words u a * entry R n a b)

open scoped Classical in
def probes (n : ℕ) (u v : Row) : Finset SiteWord :=
  insert (axisSite 1 one_pos) (insert (axisSite 2 zero_lt_two)
    (((words u).support ×ˢ (words v).support).image fun p => link (shifted n p.1) p.2))

theorem reading_congr {R' : SiteWord → ℝ} (n : ℕ) (u v : Row)
    (h : ∀ w ∈ probes n u v, R w = R' w) : readingAt R n u v = readingAt R' n u v := by
  classical
  have h₁ : R (axisSite 1 one_pos) = R' (axisSite 1 one_pos) := h _ (by simp [probes])
  have h₂ : R (axisSite 2 zero_lt_two) = R' (axisSite 2 zero_lt_two) := h _ (by simp [probes])
  have hu : unit R = unit R' := by rw [unit,unit,h₁]
  have he : exponent R = exponent R' := by rw [exponent,exponent,h₂,hu]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
  have hl : R (link (shifted n a) b) = R' (link (shifted n a) b) :=
    h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)))
  simp only [entry,hl,he,hu]

include d in
theorem reading_continuousAt (n : ℕ) (u v : Row) :
    ContinuousAt (fun R => readingAt R n u v) (sample x.val) :=
  tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun a _ =>
    (((entry_continuousAt d x n a b).tendsto.const_mul (words u a)).const_mul (words v b))

include hν hS hp in
theorem reading_eq (n : ℕ) (u v : Row) :
    readingAt (sample x.val) n u v =
      ⟪(step d x ^ n) (combine (template d x) u),combine (template d x) v⟫_ℝ := by
  rw [combo_eq,combo_eq]
  simp only [readingAt,lin,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,entry_eq hν hS hp d x]

include hν hS hp in
theorem synchronized (n : ℕ) (u v : Row) :
    Synchronized ν S p (fun a => readingAt (grid ν S p a) n u v)
      (fun x => ⟪(step d x ^ n) (combine (template d x) u),combine (template d x) v⟫_ℝ) := by
  intro y a ha hl
  dsimp only
  rw [← reading_eq hν hS hp d y]
  exact (reading_continuousAt d y n u v).tendsto.comp (grid_limit hν hS hp y ha hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
