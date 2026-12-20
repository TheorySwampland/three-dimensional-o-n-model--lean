module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment

/-! A fixed sparse record contributes a positive log-concave weight on
one residual axis. The sampling probabilities factor out of the spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Critical.Charge
open Critical.Activation (admissible_homogeneous admissible_mul multiplier projected)
open StatisticalMechanics.PhaseDiagram

structure IsRecordResponse (F : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn F (Set.Icc (-1) 1)
  bounds : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F x ∈ Set.Ioo 0 1
  log : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x => Real.log (F x))
  log_compl : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x => Real.log (1 - F x))

def recordFactor (F : ℝ → ℝ) : Sparse.Record → ℝ → ℝ
  | none => fun _ => 1
  | some true => F
  | some false => fun x => 1 - F x

variable {N : ℕ+} {i j : Fin N} {T : Type} {F : ℝ → ℝ}

theorem IsRecordResponse.continuous_factor (hF : IsRecordResponse F) (a : Sparse.Record) :
    ContinuousOn (recordFactor F a) (Set.Icc (-1) 1) := by
  rcases a with _ | (_ | _)
  · exact continuousOn_const
  · exact continuousOn_const.sub hF.continuousOn
  · exact hF.continuousOn

theorem IsRecordResponse.factor_pos (hF : IsRecordResponse F) (a : Sparse.Record)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < recordFactor F a x := by
  rcases a with _ | (_ | _)
  · exact one_pos
  · exact sub_pos.mpr (hF.bounds _ hx).2
  · exact (hF.bounds _ hx).1

theorem IsRecordResponse.concave_log_factor (hF : IsRecordResponse F) (a : Sparse.Record) :
    ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x => Real.log (recordFactor F a x)) := by
  rcases a with _ | (_ | _)
  · exact concaveOn_const (Real.log 1) (convex_Icc _ _)
  · exact hF.log_compl
  · exact hF.log

def recordSiteWeight (u : Residual i j) (k : T → ℝ) (F : ℝ → ℝ) (ω : T → Sparse.Record)
    (t : T) (x : Transverse i j) : ℝ :=
  Real.exp (k t * x u) * recordFactor F (ω t) (x u)

theorem recordSiteWeight_axis (u : Residual i j) (k : T → ℝ) (F : ℝ → ℝ)
    (ω : T → Sparse.Record) (t : T) (x y : Transverse i j) (h : x u = y u) :
    recordSiteWeight u k F ω t x = recordSiteWeight u k F ω t y := by
  simp only [recordSiteWeight, h]

theorem admissible_recordSiteWeight (u : Residual i j) (k : T → ℝ) (hF : IsRecordResponse F)
    (ω : T → Sparse.Record) : IsChargeWeight i j (recordSiteWeight u k F ω) := by
  have hu {x : Transverse i j} (hx : x ∈ Metric.closedBall (0 : Transverse i j) 1) :
      x u ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x u).trans hx
  refine admissible_mul (f := fun t x => Real.exp (k t * x u))
    (g := fun t x => recordFactor F (ω t) (x u)) ?_ ?_
  · exact ⟨fun t => (admissible_homogeneous T u (k t)).continuousOn t,
      fun _ _ _ => Real.exp_pos _, fun t => (admissible_homogeneous T u (k t)).concave t⟩
  refine ⟨fun t => (hF.continuous_factor (ω t)).comp (EuclideanSpace.proj u).continuous.continuousOn
    (fun _ hx => hu hx), fun t _ hx => hF.factor_pos (ω t) (hu hx), fun t => ?_⟩
  exact ((hF.concave_log_factor (ω t)).comp_linearMap (EuclideanSpace.proj u).toLinearMap).subset
    (fun _ hx => hu hx) (convex_closedBall _ _)

variable [Fintype T]

/-- Only the pattern of observed sites enters this factor. -/
def recordRate (p : ℝ) (ω : T → Sparse.Record) : ℝ :=
  ∏ t, if ω t = none then 1 - p else p

theorem recordRate_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ω : T → Sparse.Record) :
    0 < recordRate p ω := by
  refine Finset.prod_pos fun t _ => ?_
  split
  · exact sub_pos.mpr hp.2
  · exact hp.1

theorem recordWeight_factor (F : ℝ → ℝ) (ω : T → Sparse.Record) (p : ℝ) (a : T → ℝ) :
    Sparse.recordWeight p (fun t => F (a t)) ω =
      recordRate p ω * ∏ t, recordFactor F (ω t) (a t) := by
  rw [Sparse.recordWeight, recordRate, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rcases ω t with _ | (_ | _) <;> simp [Sparse.weight, recordFactor]

theorem recordWeight_mul_axisSum (u : Residual i j) (k : T → ℝ) (F : ℝ → ℝ)
    (ω : T → Sparse.Record) (p : ℝ) (η : T → Spin N) :
    Sparse.recordWeight p (fun t => F ((η t).val u.val)) ω * Real.exp (axisSum u.val k η) =
      recordRate p ω * multiplier (recordSiteWeight u k F ω) η := by
  rw [recordWeight_factor F ω p (fun t => (η t).val u.val), axisSum, Real.exp_sum]
  simp only [multiplier, projected, recordSiteWeight, spinProj_apply, Finset.prod_mul_distrib]
  rw [mul_assoc, mul_comm (∏ t, recordFactor F (ω t) ((η t).val u.val))]

variable [AddCommGroup T]

theorem recordWeight_mul_torusWeight (β : ℝ) (π : Site →+ T) (u : Residual i j)
    (k : T → ℝ) (F : ℝ → ℝ) (ω : T → Sparse.Record) (p : ℝ) (η : T → Spin N) :
    Sparse.recordWeight p (fun t => F ((η t).val u.val)) ω * Real.exp (axisSum u.val k η) *
      torusWeight β π η = recordRate p ω * chargeWeight β π i j (recordSiteWeight u k F ω) η := by
  rw [recordWeight_mul_axisSum, mul_assoc, mul_comm (multiplier _ _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
