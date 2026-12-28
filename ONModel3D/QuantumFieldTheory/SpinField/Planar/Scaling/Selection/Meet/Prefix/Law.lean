module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Replace

/-! A pair of finite probability laws and the exact masses of any
observations, including zero atoms and signed test weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

variable {Ω I J : Type} [Fintype Ω]

/-- A law on full finite records. Zero atoms are permitted. -/
structure Law (Ω : Type) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  mass : ∑ x, prob x = 1

def pair (p q : Law Ω) : Pair where
  Ω := Ω
  atoms := univ
  p := p.prob
  q := q.prob
  left x _ := p.nonneg x
  right x _ := q.nonneg x

/-- Only actually attainable labels need be listed. -/
def values (f : Ω → I) : Finset I := univ.image f

theorem attained (f : Ω → I) (x : Ω) : f x ∈ values f := mem_image_of_mem _ (mem_univ _)

/-- Push forward an arbitrary signed mass by reading just one key. -/
def collect (f : Ω → I) (p : Ω → ℝ) (i : I) : ℝ :=
  ∑ x with f x = i, p x

theorem collect_sum (f : Ω → I) (p : Ω → ℝ) (W : I → ℝ) :
    ∑ i ∈ values f, collect f p i * W i = ∑ x, p x * W (f x) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := values f) (g := f)
    (fun x _ => attained f x)]
  refine sum_congr rfl fun i _ => ?_
  rw [collect, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem combined (f : Ω → I) (g : I → J) (p : Ω → ℝ) (j : J) :
    ∑ i ∈ values f with g i = j, collect f p i = collect (g ∘ f) p j := by
  simpa only [sum_filter, collect, Function.comp_apply, mul_ite, mul_one, mul_zero] using
    collect_sum f p (fun i => if g i = j then 1 else 0)

theorem collect_nonneg (p : Law Ω) (f : Ω → I) (i : I) :
    0 ≤ collect f p.prob i := sum_nonneg fun x _ => p.nonneg x

theorem collect_total (p : Law Ω) (f : Ω → I) :
    ∑ i ∈ values f, collect f p.prob i = 1 := by
  simpa only [mul_one, p.mass] using collect_sum f p.prob (fun _ => 1)

def marginal (p q : Law Ω) (f : Ω → I) : Marginal (pair p q) where
  data :=
    { Ω := I
      atoms := values f
      p := collect f p.prob
      q := collect f q.prob
      left := fun i _ => collect_nonneg p f i
      right := fun i _ => collect_nonneg q f i }
  read := f
  maps := fun x _ => attained f x
  law _ _ := sum_add_distrib

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
