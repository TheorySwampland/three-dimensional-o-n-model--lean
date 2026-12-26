module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Probe.Definition

/-! The restricted family pays the full uniform mass bound. The old
legs contribute their original product times a factor per occurrence,
independent of the selected rings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open NonGaussian
open Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ} {P N : Legs} (h : Ordered ν f A B m T η)

include h

theorem mass_le (hν : IsFreeBoundaryState betaChi ν) (s : Finset K) :
    Free.mass ν (Layer.total f s) ≤ Real.exp (4 * cap T ^ 2) * vacuum ν f s := by
  have hf := (h.interior hν (a := 1) (b := 1) (fun _ => zero_lt_one)
    (fun _ => zero_lt_one)).family hν h.rate_le
  have h₀ : 0 ≤ ∑ j ∈ s, rate T m j := Finset.sum_nonneg fun j _ => h.rate_nonneg j
  have h₁ := (Finset.sum_le_sum_of_subset_of_nonneg (f := rate T m) (Finset.subset_univ s)
    fun j _ _ => h.rate_nonneg j).trans h.rate_le
  exact (hf.vacuum_le hν s).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) (by norm_num)))
    (vacuum_pos ν f s).le)

theorem test_load (he : Access ν f A B a b P N) :
    Probe.load
      (extend ν (Layer.total f Finset.univ) (upper f A m a) (lower f B m b) (cap T))
      (extend ν (Layer.total f Finset.univ) (lower f B m b) (upper f A m a) (cap T)) P N =
      growth (cap T) ^ (P.length + N.length) * Probe.load a b P N := by
  rw [(h.visible he).load, he.load]

theorem test_cost (hν : IsFreeBoundaryState betaChi ν) (he : Access ν f A B a b P N)
    (s : Finset K) :
    Free.mass ν (Layer.total f s) * Probe.fee (P.length + N.length) *
      Probe.load
        (extend ν (Layer.total f Finset.univ) (upper f A m a) (lower f B m b) (cap T))
        (extend ν (Layer.total f Finset.univ) (lower f B m b) (upper f A m a) (cap T)) P N ≤
      testCost T P N a b * vacuum ν f s := by
  rw [h.test_load he, testCost]
  have hfee : 0 ≤ Probe.fee (P.length + N.length) := by unfold Probe.fee; positivity
  have hload := load_nonneg (fun i => (he.ha i).le) (fun i => (he.hb i).le) P N
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.mass_le hν s) hfee)
    (mul_nonneg (pow_nonneg (growth_pos h.cap_nonneg).le _) hload)).trans_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered
