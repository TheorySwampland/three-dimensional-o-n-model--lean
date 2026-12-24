module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Quadratic
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Compare
public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Row
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Bound
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The transverse two-point function of a graph with an axial site field. It is
symmetric, nonnegative and decreasing in the field. A global rotation gives
the row sums, and a local one gives the capacity bound. The curvature of the
turned legs is a sum of squared angle differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open ExternalField.Decay (graphAction)

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {h h' : I → ℝ} {κ : K → I} {g d : K → ℝ}


/-- The two-point function of the coordinate `j`. -/
def kernel (i j : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (x y : I) : ℝ :=
  mean (act i u v J h) fun σ => (σ x).val j * (σ y).val j

/-- The site field along one axis as a table over all axes. -/
def profile (i : Fin N) (h : I → ℝ) (x : I) (c : Fin N) : ℝ := if c = i then h x else 0

theorem act_eq (i : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) :
    act i u v J h = graphAction u v J (profile i h) 0 := by
  funext σ
  simp [act, graphAction, projection, profile]

theorem kernel_eq (x y : I) : kernel i j u v J h x y =
    ExternalField.Decay.pair j u v J (profile i h) 0 x y := by
  rw [kernel, ExternalField.Decay.pair, act_eq]

omit [Fintype I] in
theorem profile_free (hij : i ≠ j) (x : I) : profile i h x j = 0 := by simp [profile, hij.symm]

theorem kernel_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x y : I) :
    0 ≤ kernel i j u v J h x y := by
  classical
  rw [kernel_eq]
  exact ExternalField.Decay.pair_nonneg hJ (profile_free hij) (fun _ => rfl) x y

theorem kernel_comm (x y : I) : kernel i j u v J h x y = kernel i j u v J h y x := by
  simp only [kernel, mul_comm]

theorem kernel_anti (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ h' x) (x y : I) :
    kernel i j u v J h' x y ≤ kernel i j u v J h x y := mean_pair_anti h2 h4 hij hJ hh hle x y

/-- The row sum of the kernel with the field is the axial mean. -/
theorem kernel_ward (hij : i ≠ j) (x : I) :
    mean (act i u v J h) (fun σ => (σ x).val i) = ∑ y, h y * kernel i j u v J h x y := by
  have hd := ExternalField.Decay.ward (f := fun _ => 1) (u := u) (v := v) (J := J)
    hij.symm (profile_free (h := h) hij) (A := 0) (fun _ => rfl) x
  have hc (σ : I → Spin N) :
      LayerBridge.Capacity.current u v J j i (fun _ => 1) σ = 0 := by
    simp [LayerBridge.Capacity.current]
  simp only [hc, neg_zero, zero_add, one_mul] at hd
  rw [act_eq, hd, ExternalField.Decay.mean_torque]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kernel_comm, kernel_eq]
  simp [profile]

theorem kernel_row_le_one (hij : i ≠ j) (x : I) : ∑ y, h y * kernel i j u v J h x y ≤ 1 := by
  rw [← kernel_ward hij]
  exact LayerBridge.Capacity.mean_le (continuous_act _ _ _ _ _)
    (ExternalField.Decay.continuous_coord x i) fun σ =>
      (abs_le.mp (ExternalField.Decay.abs_coord_le x i σ)).2

/-- The row estimate with a site weight. -/
theorem kernel_row (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : I → ℝ} (hf : ∀ x, 0 ≤ f x) (m : I) :
    ∑ x, f x * (h x * kernel i j u v J h x m) ≤ f m + ∑ e, J e * |f (u e) - f (v e)| *
      (kernel i j u v J h (u e) m + kernel i j u v J h (v e) m) := by
  have hr := ExternalField.Decay.row_le (u := u) (v := v) (A := 0) hij.symm hJ
    (profile_free (h := h) hij) (fun _ _ => le_rfl) (fun _ => rfl) hf m
  simp only [← kernel_eq, profile, ite_true, Pi.zero_apply, mul_zero, sub_zero] at hr
  exact hr

theorem mean_double {F : K → K → (I → Spin N) → ℝ} {H : (I → Spin N) → ℝ} (hH : Continuous H)
    (hF : ∀ k l, Continuous (F k l)) (c : K → K → ℝ) :
    mean H (fun σ => ∑ k, ∑ l, c k l * F k l σ) = ∑ k, ∑ l, c k l * mean H (F k l) := by
  have h1 (k : K) : mean H (fun σ => ∑ l, c k l * F k l σ) = ∑ l, c k l * mean H (F k l) := by
    have h := ExternalField.Decay.mean_combine hH (c k) (fun _ => 0) (F k) (F k) (hF k) (hF k)
    simpa using h
  have h := ExternalField.Decay.mean_combine hH (fun _ : K => 1) (fun _ => 0)
    (fun k σ => ∑ l, c k l * F k l σ) (fun k σ => ∑ l, c k l * F k l σ)
    (fun k => continuous_finsetSum _ fun l _ => (hF k l).const_mul _)
    (fun k => continuous_finsetSum _ fun l _ => (hF k l).const_mul _)
  simp only [one_mul, zero_mul, add_zero, h1] at h
  exact h

/-- The capacity bound for two groups of legs and an interpolating profile. -/
theorem kernel_capacity (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f g r : I → ℝ}
    (hf : ∀ x, r x * f x = f x) (hg : ∀ x, r x * g x = 0) :
    ∑ x, ∑ y, f x * g y * kernel i j u v J (fun z => f z + g z) x y ≤
      LayerBridge.Capacity.cost u v J r := by
  have h := LayerBridge.Capacity.transverse_le (N := N) (a := j) (j := i) (U := fun _ => 0) u v hJ
    hij.symm continuous_const (fun _ _ _ => rfl) hf hg 1 1
  have he : LayerBridge.Capacity.field (N := N) u v J i f g 1 1 (fun _ => 0) =
      act i u v J fun z => f z + g z := by
    funext σ
    simp only [LayerBridge.Capacity.field, act, projection, add_mul, Finset.sum_add_distrib,
      add_zero, one_mul]
    ring
  have hH := continuous_act (N := N) i u v J fun z => f z + g z
  have hz (q : I → ℝ) : mean (act (N := N) i u v J fun z => f z + g z) (projection q j) = 0 := by
    have h1 := ExternalField.Decay.mean_combine hH q (fun _ => 0) (fun x σ => (σ x).val j)
      (fun x σ => (σ x).val j) (fun x => ExternalField.Decay.continuous_coord x j)
      (fun x => ExternalField.Decay.continuous_coord x j)
    simp only [zero_mul, add_zero] at h1
    refine h1.trans (Finset.sum_eq_zero fun x _ => ?_)
    rw [act_eq, ExternalField.Decay.mean_axis (profile_free hij) (fun _ => rfl), mul_zero]
  rw [he, one_mul, one_mul, covariance, hz, zero_mul, sub_zero] at h
  refine le_of_eq_of_le ?_ h
  have h2 := mean_double (K := I) hH (F := fun x y σ => (σ x).val j * (σ y).val j)
    (fun x y => (ExternalField.Decay.continuous_coord x j).mul
      (ExternalField.Decay.continuous_coord y j)) (fun x y => f x * g y)
  refine h2.symm.trans (congrArg _ (funext fun σ => ?_))
  rw [projection, projection, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [Fintype I] in
theorem sum_legTotal [Fintype I] [DecidableEq I] (F : I → ℝ) :
    ∑ y, legTotal κ g y * F y = ∑ k, g k * F (κ k) := by
  simp only [legTotal, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ κ fun k => g k * F (κ k)]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2]

/-- The curvature as a sum over pairs of legs. -/
theorem legCurvature_eq [DecidableEq I] (hij : i ≠ j) :
    2 * legCurvature (N := N) i j u v J κ g d (legTotal κ g) =
      ∑ k, ∑ l, g k * g l * (d k - d l)^2 *
        kernel i j u v J (legTotal κ g) (κ k) (κ l) := by
  let Q := kernel (N := N) i j u v J (legTotal κ g)
  have hH := continuous_act (N := N) i u v J (legTotal κ g)
  have h1 : mean (act i u v J (legTotal κ g))
      (fun σ : I → Spin N => ∑ k, g k * (d k)^2 * (σ (κ k)).val i) =
        ∑ k, ∑ l, g k * g l * (d k)^2 * Q (κ k) (κ l) := by
    have h := ExternalField.Decay.mean_combine hH (fun k => g k * (d k)^2) (fun _ => 0)
      (fun k σ => (σ (κ k)).val i) (fun k σ => (σ (κ k)).val i)
      (fun k => ExternalField.Decay.continuous_coord _ i)
      (fun k => ExternalField.Decay.continuous_coord _ i)
    simp only [zero_mul, add_zero] at h
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [kernel_ward hij, sum_legTotal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : mean (act i u v J (legTotal κ g))
      (fun σ : I → Spin N => (∑ k, g k * d k * (σ (κ k)).val j)^2) =
        ∑ k, ∑ l, g k * g l * (d k * d l) * Q (κ k) (κ l) := by
    refine Eq.trans (congrArg _ (funext fun σ => ?_)) (mean_double hH
      (F := fun k l σ => (σ (κ k)).val j * (σ (κ l)).val j)
      (fun k l => (ExternalField.Decay.continuous_coord _ j).mul
        (ExternalField.Decay.continuous_coord _ j)) fun k l => g k * g l * (d k * d l))
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h3 : ∑ k, ∑ l, g k * g l * (d k)^2 * Q (κ k) (κ l) =
      ∑ k, ∑ l, g k * g l * (d l)^2 * Q (κ k) (κ l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [show Q (κ l) (κ k) = Q (κ k) (κ l) from kernel_comm _ _]
    ring
  rw [legCurvature, h1, h2, two_mul]
  nth_rewrite 2 [h3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
