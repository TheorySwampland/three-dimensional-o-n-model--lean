module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Triple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Positive

/-! The inequality of tensor/endpoint.md at a fixed mark: the antisymmetric six-point
differences between the mark and a weighted sum of others are bounded by the first
moment and the third moment. The mark at `x` occurs once, and a repeated mark costs at
most the first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Growth (table triple)
open Growth.Chain (mixture_first mixture_order mixture_three measurable_reading pair_bound
  table_limit)
open scoped unitInterval Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The antisymmetric six-point difference of two marks. -/
def turn (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b x y : Site) : ℝ :=
  table i j ν {a,x,x} {b,y,y} - table i j ν {b,x,x} {a,y,y}

/-- The bound of the third moment, a sum over the mark in the middle. -/
def third (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b x y z : Site) : ℝ :=
  (table i j ν {y,y,z,z} {a,b,x,x} + table i j ν {x,x,z,z} {a,b,y,y} +
    table i j ν {x,x,y,y} {a,b,z,z}) / 8

/-- The Cauchy inequality for a finite measure and a nonnegative density. -/
theorem weighted_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : ∀ s, 0 ≤ f s) (h0 : Integrable f μ) (h1 : Integrable (fun s => f s * g s) μ)
    (h2 : Integrable (fun s => f s * g s ^ 2) μ) :
    (∫ s, f s * g s ∂μ) ^ 2 ≤ (∫ s, f s ∂μ) * ∫ s, f s * g s ^ 2 ∂μ := by
  have hq (t : ℝ) : 0 ≤ (∫ s, f s ∂μ) * (t * t) + (-2 * ∫ s, f s * g s ∂μ) * t +
      ∫ s, f s * g s ^ 2 ∂μ := by
    have h3 : (∫ s, f s * (t - g s) ^ 2 ∂μ) = (∫ s, f s ∂μ) * (t * t) +
        (-2 * ∫ s, f s * g s ∂μ) * t + ∫ s, f s * g s ^ 2 ∂μ := by
      have h4 : (fun s => f s * (t - g s) ^ 2) = fun s =>
          (f s * (t * t) + f s * g s * (-2 * t)) + f s * g s ^ 2 := by
        funext s
        ring
      have h5 : Integrable (fun s => f s * (t * t) + f s * g s * (-2 * t)) μ :=
        (h0.mul_const _).add (h1.mul_const _)
      rw [h4,integral_add h5 h2,integral_add (h0.mul_const _) (h1.mul_const _),integral_mul_const,
        integral_mul_const]
      ring
    rw [← h3]
    exact integral_nonneg fun s => mul_nonneg (hf s) (sq_nonneg _)
  have h := discrim_le_zero hq
  rw [discrim] at h
  nlinarith

section Finite

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (hβ : 0 ≤ β) (π : Site →+ T)
  {S : Finset Site} {c : Site → ℝ}

include hβ in
theorem torus_cauchy (hij : i ≠ j) (hc : ∀ y, 0 ≤ c y) (a b x : Site) :
    (∑ y ∈ S, c y * (|turn i j (torusState N β π) a b x y| / 4)) ^ 2 ≤
      triple i j (torusState N β π) x a b / 2 * ∑ y ∈ S, ∑ z ∈ S, c y * c z *
        min (triple i j (torusState N β π) x a b / 2) (third i j (torusState N β π) a b x y z) := by
  let μ := Growth.Chain.mixture hβ i j π {(a,b)} fun _ => 1
  have h1 (p : Site × Site) : (0:ℝ) ≤ (fun _ : Site × Site => (1:ℝ)) p := zero_le_one
  have hm := measurable_reading
  have hb (s : Site → I) (y : Site) : 0 ≤ (s y : ℝ) ∧ (s y : ℝ) ≤ 1 := (s y).2
  have i1 : Integrable (fun s : Site → I => (s x : ℝ)) μ :=
    (integrable_const (1:ℝ)).mono' (hm x).aestronglyMeasurable (.of_forall fun s => by
      rw [Real.norm_of_nonneg (hb s x).1]; exact (hb s x).2)
  have i2 (y : Site) : Integrable (fun s : Site → I => (s x : ℝ) * s y) μ :=
    (integrable_const (1:ℝ)).mono' ((hm x).mul (hm y)).aestronglyMeasurable
      (.of_forall fun s => pair_bound s x y)
  have b3 (s : Site → I) (y z : Site) : (s x : ℝ) * s y * s z ≤ s x :=
    (mul_le_of_le_one_right (mul_nonneg (hb s x).1 (hb s y).1) (hb s z).2).trans
      (mul_le_of_le_one_right (hb s x).1 (hb s y).2)
  have p3 (s : Site → I) (y z : Site) : 0 ≤ (s x : ℝ) * s y * s z :=
    mul_nonneg (mul_nonneg (hb s x).1 (hb s y).1) (hb s z).1
  have i3 (y z : Site) : Integrable (fun s : Site → I => (s x : ℝ) * s y * s z) μ :=
    i1.mono' (((hm x).mul (hm y)).mul (hm z)).aestronglyMeasurable (.of_forall fun s => by
      rw [Real.norm_of_nonneg (p3 s y z)]; exact b3 s y z)
  have e1 : (∫ s, (s x : ℝ) ∂μ) = triple i j (torusState N β π) x a b / 2 := by
    rw [mixture_first hβ π _ hij h1 x,Finset.sum_singleton,one_mul]
  have e2 (s : Site → I) : (s x : ℝ) * (∑ y ∈ S, c y * (s y : ℝ)) =
      ∑ y ∈ S, c y * ((s x : ℝ) * s y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have e3 (s : Site → I) : (s x : ℝ) * (∑ y ∈ S, c y * (s y : ℝ)) ^ 2 =
      ∑ y ∈ S, ∑ z ∈ S, c y * c z * ((s x : ℝ) * s y * s z) := by
    rw [sq,Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have j2 : Integrable (fun s : Site → I => (s x : ℝ) * ∑ y ∈ S, c y * (s y : ℝ)) μ := by
    simp only [e2]
    exact integrable_finsetSum _ fun y _ => (i2 y).const_mul _
  have j3 : Integrable (fun s : Site → I => (s x : ℝ) * (∑ y ∈ S, c y * (s y : ℝ)) ^ 2) μ := by
    simp only [e3]
    exact integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => (i3 y z).const_mul _
  have hw := weighted_cauchy (fun s => (hb s x).1) i1 j2 j3
  simp only [e2,e3] at hw
  rw [integral_finsetSum _ fun y _ => (i2 y).const_mul _,
    integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => (i3 y z).const_mul _,e1] at hw
  simp only [integral_finsetSum _ fun z _ => (i3 _ z).const_mul _,integral_const_mul] at hw
  have h0 : 0 ≤ triple i j (torusState N β π) x a b / 2 := by
    rw [← e1]
    exact integral_nonneg fun s => (hb s x).1
  have hl : ∑ y ∈ S, c y * (|turn i j (torusState N β π) a b x y| / 4) ≤
      ∑ y ∈ S, c y * ∫ s, (s x : ℝ) * s y ∂μ := by
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hc y)
    have ho := mixture_order (i := i) (j := j) hβ π {(a,b)} (c := fun _ => 1) hij h1 x y
    rw [Finset.sum_singleton,one_mul] at ho
    rw [div_le_iff₀ four_pos,mul_comm]
    exact ho
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => mul_nonneg (hc y) (by positivity)) hl 2).trans
    (hw.trans (mul_le_mul_of_nonneg_left ?_ h0))
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (le_min ?_ ?_) (mul_nonneg (hc y) (hc z))
  · rw [← e1]
    exact integral_mono (i3 y z) i1 fun s => b3 s y z
  · exact mixture_three hβ π hij a b x y z

end Finite

/-- The mark at `x` against a weighted sum of marks, for a boundary state. -/
theorem fixed_cauchy (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (S : Finset Site)
    {c : Site → ℝ} (hc : ∀ y, 0 ≤ c y) (a b x : Site) :
    (∑ y ∈ S, c y * (|turn i j ν a b x y| / 4)) ^ 2 ≤
      triple i j ν x a b / 2 * ∑ y ∈ S, ∑ z ∈ S, c y * c z *
        min (triple i j ν x a b / 2) (third i j ν a b x y z) := by
  have ht := table_limit h i j
  have h3 : Tendsto (fun k => triple i j (torusState N β (dyadicProjection k)) x a b / 2) atTop
      (𝓝 (triple i j ν x a b / 2)) := (ht _ _).div_const 2
  refine le_of_tendsto_of_tendsto ((tendsto_finsetSum S fun y _ =>
    ((((ht _ _).sub (ht _ _)).abs.div_const 4).const_mul (c y))).pow 2)
    (h3.mul (tendsto_finsetSum S fun y _ => tendsto_finsetSum S fun z _ =>
      (h3.min ((((ht _ _).add (ht _ _)).add (ht _ _)).div_const 8)).const_mul (c y * c z)))
    (.of_forall fun k => torus_cauchy h.pos.le (dyadicProjection k) hij hc a b x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
