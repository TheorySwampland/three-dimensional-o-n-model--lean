module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Far
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Apart

/-! Only marks of positive weight need a surviving auxiliary dipole.
The terminal site and all retained marks are local, but the current
entrance and its residual radii may depend on the entire prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Bridge.Chain.Adaptive (weakPrice_nonneg padUnit tupleCost)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain Comparable state Priced response_state)
open Relative.Probe (frame)
open NonGaussian.Threshold (axial)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {m B ℓ v j : ℕ}
    {D : Finset Site} {p : S.I → ℝ} {d : Site → ℝ} {f : Site → Site} {ρ C e n : ℝ}

def tupleFee (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (m ℓ j : ℕ) (C e : ℝ) : ℝ :=
  e * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C)

theorem tupleFee_nonneg (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (he : 0 ≤ e) (ρ : ℝ) (m ℓ j : ℕ) : 0 ≤ tupleFee ν ρ m ℓ j C e :=
  mul_nonneg he (mul_nonneg (div_nonneg (by positivity) (Threshold.axial_pos hν _).le)
    (Long.Cone.Calm.tupleCost_nonneg hν ρ _ _ _ hC))

theorem tuple_positive {w : Fin m → ↥D} (hd : ∀ x ∈ D, 0 ≤ d x ∧ d x ≤ 1)
    (hw : product (d ∘ Subtype.val) w ≠ 0) (i : Fin m) : 0 < d (w i).val := by
  refine lt_of_le_of_ne (hd _ (w i).property).1 ?_
  intro hz
  exact hw (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)

theorem Pads.pair (hh : Pads ν S v j D p d f)
    (hi : Indexed S) (hf : frame S.o v ⊆ domain S) (hD : D ⊆ frame S.o v)
    (hp : p ≤ S.q) (hq : S.q ≤ 1) {x : Site} (hx : x ∈ D) (hd : 0 < d x) :
    axial ν (2^j) / 4 ≤ (Twist.Row.Retain.Calm.state S p).pair x (f x) := by
  obtain ⟨ht,_,hg⟩ := hh.good x hx hd
  rw [response_state hi, hi.right (hf (hD hx)), hi.right (hf ht)] at hg
  refine hg.trans (mul_le_of_le_one_left ((Twist.Row.Retain.Calm.state S p).nonneg _) ?_)
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr
    ((hp.trans hq) _))).trans (Real.sqrt_le_one.mpr ((hp.trans hq) _))

theorem Pads.spaced (hh : Pads ν S v j D p d f)
    (hi : Indexed S) (hf : frame S.o v ⊆ domain S) (hc : Comparable ν S v)
    (hD : D ⊆ frame S.o v) (hν : IsFreeBoundaryState betaChi ν)
    (hp₀ : 0 ≤ p) (hp : p ≤ S.q) (hq : S.q ≤ 1)
    (hd : ∀ x ∈ D, 0 ≤ d x ∧ d x ≤ 1) (hn : ∑ x ∈ D, d x ≤ n)
    (hC : 0 < C) (he : 0 ≤ e) (a b : S.I)
    (ht : Priced ν ρ (m+2) B C S v (S.panel v : Set S.I) b ℓ j e) :
    Volume.spaced S.graph a b D S.P p d (S.loc b) (m+2) B ℓ ≤
      tupleFee ν ρ m ℓ j C e * Volume.fare S D p f a m (padUnit ν ρ j C) n := by
  have hV := (Long.Cone.Calm.padUnit_pos hν ρ j hC).le
  have hF := tupleFee_nonneg hν hC he ρ m ℓ j
  have hd' : 0 ≤ (d ∘ Subtype.val : ↥D → ℝ) := fun x => (hd _ x.property).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hh.fare hi hf hc hD hν hp₀ hp hq hd hn hV a m) hF)
  rw [Finset.mul_sum]
  unfold Volume.spaced
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (spread (m+2) (Subtype.val : ↥D → Site) (S.loc b) B ℓ))
    (fun w _ _ => mul_nonneg hF (mul_nonneg (product_nonneg hd' w)
      (weakPrice_nonneg (Real.sqrt_nonneg _) hV))))
  refine Finset.sum_le_sum fun w hw => ?_
  let W := List.ofFn fun i => S.P (w i).val
  have hm (z : S.I) (hz : z ∈ W) : ∃ i, S.P (w i).val = z := List.mem_ofFn.mp hz
  have hloc : W.map S.loc = List.ofFn fun i => (w i).val := by
    unfold W
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => hi.right (hf (hD (w i).property)))
  unfold marks
  rw [integral_const_mul, price, mul_left_comm (tupleFee ..)]
  by_cases h0 : product (d ∘ Subtype.val) w = 0
  · simp only [h0, zero_mul, le_refl]
  refine mul_le_mul_of_nonneg_left ?_ (product_nonneg hd' w)
  have hl := ht (w := W) (u := a) (f := f) hp₀ hp List.length_ofFn
    (fun z hz => by
      obtain ⟨i,rfl⟩ := hm z hz
      exact Arrival.mem_panel.mpr (by rw [hi.right (hf (hD (w i).property))]; exact hD (w i).property))
    (by rw [hloc]; exact (Finset.mem_filter.mp hw).2)
    (fun z hz => by
      obtain ⟨i,rfl⟩ := hm z hz
      rw [hi.right (hf (hD (w i).property))]
      have hu := hh.good _ (w i).property (tuple_positive hd h0 i)
      exact ⟨hu.1,hu.2.1⟩)
    (fun z hz => by
      obtain ⟨i,rfl⟩ := hm z hz
      rw [hi.right (hf (hD (w i).property))]
      exact hh.pair hi hf hD hp hq (w i).property (tuple_positive hd h0 i))
  rw [hloc] at hl
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
