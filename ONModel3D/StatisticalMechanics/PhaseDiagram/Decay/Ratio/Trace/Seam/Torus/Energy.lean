module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus.Site
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model

/-! The energy of a dyadic torus is the energy of the two halves plus the energy of the
bonds across the two planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus

open StatMech.FrontierA
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {L : ℕ} {k : Fin 3} {f : DyadicTorus L → DyadicTorus L → ℝ}

def reflect (L : ℕ) (k : Fin 3) : Equiv.Perm (DyadicTorus L) :=
  Function.Involutive.toPerm (isingTorusReflectSite k) (isingTorusReflectSite_involutive k)

/-- A pair sum over the bonds of the half in one direction. -/
def inner (k i : Fin 3) (f : DyadicTorus L → DyadicTorus L → ℝ) : ℝ :=
  ∑ t, if isingTorusInLowerHalf k t ∧ isingTorusInLowerHalf k (t + isingTorusStep i) then
    f t (t + isingTorusStep i) else 0

/-- The pair function of the reflected sites. -/
def mirrored (k : Fin 3) (f : DyadicTorus L → DyadicTorus L → ℝ) :
    DyadicTorus L → DyadicTorus L → ℝ :=
  fun s t => f (isingTorusReflectSite k s) (isingTorusReflectSite k t)

theorem sum_side {i : Fin 3} (h : i ≠ k) (f : DyadicTorus L → DyadicTorus L → ℝ) :
    ∑ t, f t (t + isingTorusStep i) = inner k i f + inner k i (mirrored k f) := by
  have hr : inner k i (mirrored k f) =
      ∑ t, if isingTorusInLowerHalf k t then 0 else f t (t + isingTorusStep i) := by
    rw [← Equiv.sum_comp (reflect L k)]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = if isingTorusInLowerHalf k (isingTorusReflectSite k t) then 0 else
      f (isingTorusReflectSite k t) (isingTorusReflectSite k t + isingTorusStep i)
    simp only [lower_add_iff h, and_self, mirrored, isingTorusReflectSite_add_step_of_ne k i h,
      isingTorusReflectSite_not_lower_iff, ite_not]
  rw [hr, inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [lower_add_iff h, and_self]
  split_ifs <;> simp

theorem sum_normal (hf : ∀ s t, f s t = f t s) :
    ∑ t, f t (t + isingTorusStep k) = inner k k f + inner k k (mirrored k f) +
      ∑ t, if isingTorusInLowerHalf k t then
        (crossing k t : ℝ) * f t (isingTorusReflectSite k t) else 0 := by
  have hr : inner k k (mirrored k f) = ∑ t, if isingTorusInLowerHalf k t ∨
      isingTorusInLowerHalf k (t + isingTorusStep k) then 0 else f t (t + isingTorusStep k) := by
    rw [← Equiv.sum_comp ((Equiv.addRight (isingTorusStep k)).trans (reflect L k))]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = if isingTorusInLowerHalf k (isingTorusReflectSite k (t + isingTorusStep k)) ∨
      isingTorusInLowerHalf k (isingTorusReflectSite k (t + isingTorusStep k) +
        isingTorusStep k) then 0 else f (isingTorusReflectSite k (t + isingTorusStep k))
          (isingTorusReflectSite k (t + isingTorusStep k) + isingTorusStep k)
    rw [show isingTorusReflectSite k (t + isingTorusStep k) + isingTorusStep k =
      isingTorusReflectSite k t by rw [isingTorusReflectSite_add_step_same, sub_add_cancel],
      mirrored, hf]
    simp only [isingTorusReflectSite_not_lower_iff]
    by_cases h1 : isingTorusInLowerHalf k t <;>
      by_cases h2 : isingTorusInLowerHalf k (t + isingTorusStep k) <;> simp [h1, h2]
  have hc : (∑ t, if isingTorusInLowerHalf k t then
        (crossing k t : ℝ) * f t (isingTorusReflectSite k t) else 0) =
      (∑ t, if isingTorusInLowerHalf k t ∧ ¬ isingTorusInLowerHalf k (t + isingTorusStep k) then
        f t (t + isingTorusStep k) else 0) +
      ∑ t, if ¬ isingTorusInLowerHalf k t ∧ isingTorusInLowerHalf k (t + isingTorusStep k) then
        f t (t + isingTorusStep k) else 0 := by
    have hs : (∑ t, if ¬ isingTorusInLowerHalf k t ∧
        isingTorusInLowerHalf k (t + isingTorusStep k) then f t (t + isingTorusStep k) else 0) =
        ∑ t, if isingTorusInLowerHalf k t ∧ ¬ isingTorusInLowerHalf k (t - isingTorusStep k) then
          f t (isingTorusReflectSite k t) else 0 := by
      rw [← Equiv.sum_comp (Equiv.addRight (isingTorusStep k)) (fun t =>
        if isingTorusInLowerHalf k t ∧ ¬ isingTorusInLowerHalf k (t - isingTorusStep k) then
          f t (isingTorusReflectSite k t) else 0)]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      by_cases h : ¬ isingTorusInLowerHalf k t ∧ isingTorusInLowerHalf k (t + isingTorusStep k)
      · rw [ite_eq_left h, ite_eq_left h.symm,
          ← sub_step_eq h.2 (by rw [add_sub_cancel_right]; exact h.1), add_sub_cancel_right, hf]
      · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]
    rw [hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : isingTorusInLowerHalf k t
    · by_cases h1 : isingTorusInLowerHalf k (t + isingTorusStep k)
      · by_cases h2 : isingTorusInLowerHalf k (t - isingTorusStep k) <;> simp [crossing, h, h1, h2]
      · rw [add_step_eq h h1]
        have h1' := h1
        rw [add_step_eq h h1] at h1'
        by_cases h2 : isingTorusInLowerHalf k (t - isingTorusStep k) <;>
          simp [crossing, h, h1, h1', h2, add_mul]
    · simp [h]
  rw [hc, hr, inner, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : isingTorusInLowerHalf k t <;>
    by_cases h2 : isingTorusInLowerHalf k (t + isingTorusStep k) <;> simp [h1, h2]

theorem sum_edge (f : DyadicTorus L → DyadicTorus L → ℝ) :
    ∑ e : Edge L k, f (source e).1 (target e).1 = ∑ i, inner k i f := by
  refine (Finset.sum_subtype (Finset.univ.filter fun e : DyadicTorus L × Fin 3 =>
    isingTorusInLowerHalf k e.1 ∧ isingTorusInLowerHalf k (e.1 + isingTorusStep e.2))
    (by simp) (fun e => f e.1 (e.1 + isingTorusStep e.2))).symm.trans ?_
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem energy_split {N : ℕ+} (k : Fin 3) (η : DyadicTorus L → Spin N) :
    torusEnergy (dyadicProjection L) η =
      exchange (source (k := k)) target (fun _ => 1) (fun x => η x.1) +
      exchange (source (k := k)) target (fun _ => 1) (fun x => η (isingTorusReflectSite k x.1)) +
      ∑ x : Periodic.Half L k, (crossing k x.1 : ℝ) *
        ⟪(η x.1).val, (η (isingTorusReflectSite k x.1)).val⟫_ℝ := by
  let f (s t : DyadicTorus L) : ℝ := ⟪(η s).val, (η t).val⟫_ℝ
  have hf (s t) : f s t = f t s := real_inner_comm _ _
  have h1 : exchange (source (k := k)) target (fun _ => 1) (fun x => η x.1) =
      ∑ i, inner k i f := by
    rw [← sum_edge]
    exact Finset.sum_congr rfl fun e _ => one_mul _
  have h2 : exchange (source (k := k)) target (fun _ => 1)
      (fun x => η (isingTorusReflectSite k x.1)) = ∑ i, inner k i (mirrored k f) := by
    rw [← sum_edge]
    exact Finset.sum_congr rfl fun e _ => one_mul _
  have h3 : (∑ x : Periodic.Half L k, (crossing k x.1 : ℝ) * f x.1 (isingTorusReflectSite k x.1)) =
      ∑ t, if isingTorusInLowerHalf k t then
        (crossing k t : ℝ) * f t (isingTorusReflectSite k t) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun t : DyadicTorus L =>
      isingTorusInLowerHalf k t) (by simp)
      (fun t => (crossing k t : ℝ) * f t (isingTorusReflectSite k t))).symm
  have h0 : torusEnergy (dyadicProjection L) η = ∑ i, ∑ t, f t (t + isingTorusStep i) := by
    rw [torusEnergy, Finset.sum_comm]
    simp only [dyadicProjection_step]
    rfl
  rw [h0, h1, h2]
  refine Eq.trans ?_ (congrArg _ h3.symm)
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i => inner k i f + _) (Finset.mem_univ k), sum_normal hf,
    Finset.sum_congr rfl fun i hi => sum_side (Finset.ne_of_mem_erase hi) f]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus
end
