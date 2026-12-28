module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.RootMean

/-! The diameter error at a fixed root only requires separated
posteriors on tuples containing that root. Opposite outer faces of the
table need no uniform estimate against one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior
open scoped Classical

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {ν : Grid.Law} {n : ℕ} {M L : ℝ}

/-- A tuple used at the larger diameter but omitted at the smaller one. -/
def tail (T : Ω → Grid.Table I) (M L : ℝ) (i : Fin n → I) : Prop :=
  ∃ ω, Grid.Included (T ω) M n i ∧ ¬Chain.close (T ω) L n i

def MeanTail (π : Measure Ω) (T : Ω → Grid.Table I) (ν : Grid.Law)
    (M L : ℝ) (n : ℕ) (F : ℝ) : Prop :=
  ∀ i : Fin n → I, tail T M L i → ∃ k : Fin n, ∀ b,
    (∫ ω, distance (T ω) ν i b k ∂π) ≤ F

section Fixed

variable {T : Grid.Table I}

def tailCost (T : Grid.Table I) (ν : Grid.Law) (M L : ℝ) (n : ℕ) (x : Sample I) : ℝ :=
  totalCost I n fun i b => if Grid.Included T M n i ∧ ¬Chain.close T L n i then
    |derivative T ν n i b x| else 0

def TailPrices (T : Grid.Table I) (ν : Grid.Law) (M L : ℝ) (n : ℕ)
    (A : (Fin n → I) → (Fin n → Axis) → ℝ) : Prop :=
  ∀ i b, 0 ≤ A i b ∧ (Grid.Included T M n i → ¬Chain.close T L n i →
    (∫ x, |derivative T ν n i b x| ∂ν.toMeasure.prod (Grid.noise I)) ≤ A i b)

theorem TailPrices.integral {A : (Fin n → I) → (Fin n → Axis) → ℝ}
    (h : TailPrices T ν M L n A) (hT : IntegrableTable ν T) :
    Integrable (tailCost T ν M L n) (ν.toMeasure.prod (Grid.noise I)) ∧
      (∫ x, tailCost T ν M L n x ∂ν.toMeasure.prod (Grid.noise I)) ≤ totalCost I n A := by
  let f (x : Sample I) (i : Fin n → I) (b : Fin n → Axis) :=
    if Grid.Included T M n i ∧ ¬Chain.close T L n i then |derivative T ν n i b x| else 0
  refine totalCost_integral (f := f) ?_
  intro i b
  by_cases hi : Grid.Included T M n i ∧ ¬Chain.close T L n i
  · simp only [f, ite_eq_left hi]
    exact ⟨(hT n i b).abs, (h i b).2 hi.1 hi.2⟩
  simp only [f, ite_eq_right hi, integral_zero]
  exact ⟨integrable_const _, (h i b).1⟩

theorem tail_bound (ν : Grid.Law) (p : Part) (hc : T.pos T.root = 0)
    (hM : 1 ≤ M) (hle : L ≤ M) (x : Sample I) (n : ℕ) :
    |Grid.chain ν M p T (observed T x) n - Grid.chain ν L p T (observed T x) n| ≤
      4096 * M ^ 3 * tailCost T ν M L n x := by
  have hp := zero_le_one.trans hM
  rw [Grid.chain, Grid.chain, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹), tailCost, totalCost,
    mul_left_comm (4096 * M ^ 3), Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : Grid.Included T M n i
  · by_cases hd : Chain.close T L n i
    · have hj : Grid.Included T L n i := ⟨hi.1, hi.2.1, hd⟩
      simp only [ite_eq_left hi, ite_eq_left hj,
        ite_eq_right (show ¬(Grid.Included T M n i ∧ ¬Chain.close T L n i)
          from fun h => h.2 hd), sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
      exact le_rfl
    have hj : ¬Grid.Included T L n i := fun h => hd h.2.2
    have hh : Grid.Included T M n i ∧ ¬Chain.close T L n i := ⟨hi, hd⟩
    simp only [ite_eq_left hi, ite_eq_right hj, sub_zero, ite_eq_left hh, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_le p hc hM hi b) (abs_nonneg _)
  have hj : ¬Grid.Included T L n i := fun h =>
    hi ⟨h.1, h.2.1, fun a b => (h.2.2 a b).trans hle⟩
  simp [hi, hj]

theorem tail_point {A : (Fin 2 → I) → (Fin 2 → Axis) → ℝ}
    {B : (Fin 3 → I) → (Fin 3 → Axis) → ℝ} (p : Part) (hT : IntegrableTable ν T)
    (hc : T.pos T.root = 0) (hM : 1 ≤ M) (hle : L ≤ M)
    (h₂ : TailPrices T ν M L 2 A) (h₃ : TailPrices T ν M L 3 B) :
    (∫ σ, |Grid.root ν M p T σ - Grid.root ν L p T σ| ∂ν.toMeasure) ≤
      4096 * M ^ 3 * (totalCost I 2 A + totalCost I 3 B) := by
  obtain ⟨hi,hi'⟩ := h₂.integral hT
  obtain ⟨hj,hj'⟩ := h₃.integral hT
  have hp : 0 ≤ M := zero_le_one.trans hM
  have hd := ((hT.strain M p).sub (hT.strain L p)).abs
  refine (root_dist (Function.Embedding.refl I) hT hT L M p).trans ?_
  refine (integral_mono hd ((hi.add hj).const_mul (4096 * M ^ 3)) ?_).trans ?_
  · intro x
    simp only [Pi.sub_apply,Pi.add_apply,Grid.strain]
    rw [add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans
      (add_le_add (tail_bound ν p hc hM hle _ 2) (tail_bound ν p hc hM hle _ 3))
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hj]
    exact mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity)

end Fixed

variable {T : Ω → Grid.Table I} {U : Ω → Grid.Table J} {e : J ↪ I}
    {c B E F : ℝ}

theorem MeanTail.prices {π : Measure Ω} [IsProbabilityMeasure π] (h : MeanTail π T ν M L n E)
    (hT : Grid.MeasurablePlan M T) (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a)) :
    ∃ A : Ω → (Fin n → I) → (Fin n → Axis) → ℝ, (∀ ω, TailPrices (T ω) ν M L n (A ω)) ∧
      Integrable (fun ω => totalCost I n (A ω)) π ∧
      (∫ ω, totalCost I n (A ω) ∂π) ≤ Chain.tupleCount I n * meanPrice I I c B E := by
  have ex (i : Fin n → I) (b : Fin n → Axis) : ∃ f : Ω → ℝ,
      Integrable f π ∧ (∫ ω, f ω ∂π) ≤ meanPrice I I c B E ∧
      ∀ ω, 0 ≤ f ω ∧ (Grid.Included (T ω) M n i → ¬Chain.close (T ω) L n i →
        (∫ x, |derivative (T ω) ν n i b x| ∂ν.toMeasure.prod (Grid.noise I)) ≤ f ω) := by
    by_cases hi : tail T M L i
    · obtain ⟨k,hk⟩ := h i hi
      obtain ⟨hv,hv'⟩ := price_mean I I hc hB
        ((distance_test ν hT i b k).integrable π) (fun _ => distance_nonneg ..)
      refine ⟨_,hv,hv'.trans ?_,fun ω => ⟨meanPrice_nonneg I I _ hc hB,fun _ _ =>
        far_derivative hc hB (hS ω) (hV ω) i b k⟩⟩
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hk b))
        (mul_nonneg (Cluster.meanCost_pos hc hB).le (by positivity))
    · refine ⟨fun _ => 0,integrable_const _,?_,fun ω => ⟨le_rfl,fun hi' hw =>
        (hi ⟨ω,hi',hw⟩).elim⟩⟩
      rw [integral_zero]
      exact meanPrice_nonneg I I _ hc hB
  choose f hf using ex
  let A (ω : Ω) (i : Fin n → I) (b : Fin n → Axis) := f i b ω
  refine ⟨A,fun ω i b => (hf i b).2.2 ω,?_⟩
  rw [← totalCost_const]
  exact totalCost_integral (f := A) fun i b => ⟨(hf i b).1,(hf i b).2.1⟩

theorem root_mean_of_tail (π : Measure Ω) [IsProbabilityMeasure π] (p : Part)
    (h : ∀ ω, Trim (T ω) (U ω) e L)
    (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan L U)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a))
    (hz : ∀ ω, (T ω).pos (T ω).root = 0) (hL : 1 ≤ L) (hle : L ≤ M)
    (hs₂ : MeanClose π T U e ν L 2 E) (hs₃ : MeanClose π T U e ν L 3 E)
    (hl₂ : MeanTail π T ν M L 2 F) (hl₃ : MeanTail π T ν M L 3 F) :
    (∫ ω, ∫ σ, |Grid.root ν M p (T ω) σ - Grid.root ν L p (U ω) σ|
      ∂ν.toMeasure ∂π) ≤ rootPrice I J c B L M E F := by
  have hv (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) :=
    (variation_test ν e hT hU i b).integrable π
  obtain ⟨hi,hi'⟩ := hs₂.cost hU hc hB (hv 2)
  obtain ⟨hj,hj'⟩ := hs₃.cost hU hc hB (hv 3)
  obtain ⟨A,ha,hk,hk'⟩ := hl₂.prices hT hc hB hS hV
  obtain ⟨D,hd,hl,hl'⟩ := hl₃.prices hT hc hB hS hV
  have hm := hL.trans hle
  have h₁ := (hk.add hl).const_mul (4096 * M ^ 3)
  have h₂ := (hi.add hj).const_mul (4096 * L ^ 3)
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (h₁.add h₂) ?_).trans ?_
  · filter_upwards with ω
    have ht := table_integrable hc hB (hS ω) (hV ω)
    have hu := table_integrable hc hB ((h ω).retain_signal (hS ω))
      ((h ω).retain_velocity (hV ω))
    have hx := ht.root M p
    have hy := ht.root L p
    have hz' := hu.root L p
    refine (integral_mono (hx.sub hz').abs ((hx.sub hy).abs.add (hy.sub hz').abs) ?_).trans ?_
    · intro σ
      exact abs_sub_le _ _ _
    rw [integral_add' (hx.sub hy).abs (hy.sub hz').abs]
    exact add_le_add (tail_point p ht (hz ω) hm hle (ha ω) (hd ω))
      ((h ω).short_point p hc hB (hS ω) (hV ω) (hz ω) hL)
  rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul,integral_add' hk hl,
    integral_add' hi hj,rootPrice,add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hk' hl') (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim
end
