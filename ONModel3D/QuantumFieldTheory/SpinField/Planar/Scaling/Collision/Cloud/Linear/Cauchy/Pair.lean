module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear

/-! Reflection estimates on finitely supported vectors of physical words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian Filter
open Replica.Free (Legs)

variable {ν : State} {i : Fin 3} {k : ℤ} {above : Bool} {U V : Vector}

/-- Expand both sums over their actual supports, retaining the sign of
each coefficient even when the support shrank by cancellation. -/
theorem inner_eq (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (U V : Vector) :
    inner ν z n i k U V =
      ∑ u ∈ U.support, ∑ v ∈ V.support, U u * V v * Ring.gram ν z n i k u.1 u.2 v.1 v.2 := by
  simp only [inner, sum, Finset.mul_sum, mul_assoc]

theorem inner_comm (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (U V : Vector) :
    inner ν z n i k U V = inner ν z n i k V U := by
  rw [inner_eq, inner_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [mul_comm (U u), ← Ring.form_gram hν, ← Ring.form_gram hν, Replica.Reflect.form_symm hν]

theorem inner_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (hU : held (Ring.side i k above) U) : 0 ≤ inner ν z n i k U U := by
  rw [inner_eq]
  refine Ring.gram_sum_nonneg (above := !above) hν z n U.support U Prod.fst Prod.snd ?_
  simpa only [held, Bool.not_not] using hU

variable {K : Type} [Fintype K] [LinearOrder K] {z : UnitFn}
  {Γ : Ring.Gauge} {Δ C M T η δ : ℝ} {r : K → ℝ} {D : K → Ring.Zone} {t : K → ℝ} {w : Ring.Wall}

/-- One mesh threshold works for every finite signed combination in
the inner half-space. Only the exterior data enter the cost. -/
theorem cauchy_at (hp : Ring.PairedAt Γ C M T η r D t) (h : Ring.Control ν z Γ)
    (hc : Ring.CapacityAt ν z Γ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      ∀ {V : Vector}, held (Ring.side w.axis (w.height n) (!w.above)) V →
        (test ν z n (Ring.fields D z n t) s P N V) ^ 2 ≤
          inner ν z n w.axis (w.height n) V V * Ring.exteriorCostAt T Γ δ (P.length + N.length) := by
  filter_upwards [hp.cauchy h hc hw hδ] with n hn P N hP s V hV
  rw [inner_eq]
  exact hn hP s V.support V Prod.fst Prod.snd hV

theorem cauchy (hp : Ring.Paired Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Ring.Capacity ν z Δ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      ∀ {V : Vector}, held (Ring.side w.axis (w.height n) (!w.above)) V →
        (test ν z n (Ring.fields D z n t) s P N V) ^ 2 ≤
          inner ν z n w.axis (w.height n) V V * Ring.exteriorCost T Δ δ (P.length + N.length) :=
  cauchy_at hp.general (h.control hg) hc.general hw hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
