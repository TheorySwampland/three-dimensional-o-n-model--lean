module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius

/-! The reflected norm of a window with the lattice Laplacian across a gap,
summable/double.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open Infrared (step scalarLaplace scalarLaplace_apply)
open Radial (lap rad)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f g : Site →₀ ℝ} {n : Normal} {m : ℤ} {r t : ℕ}

theorem sum_neighbour (f : Site →₀ ℝ) (x : Site) :
    scalarLaplace f x = 6 * f x - ∑ k : Fin 3, (f (x + step k) + f (x + -step k)) := by
  rw [scalarLaplace_apply,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [sub_eq_add_neg]
  ring

/-- Reflections commute with the lattice Laplacian. -/
theorem laplace_reflect (hn : IsFace n) (m : ℤ) (f : Site →₀ ℝ) :
    reflect n m (scalarLaplace f) = scalarLaplace (reflect n m f) := by
  ext x
  have h := sum_turn hn fun y => f (n.mirror m x + y)
  have he (y : Site) : n.mirror m (x + y) = n.mirror m x + (y - n.ht y • n.v) := by
    simp only [Normal.mirror,map_add,sub_smul,add_smul]
    abel
  rw [reflect_apply,sum_neighbour,sum_neighbour]
  simp only [reflect_apply,he]
  rw [h]

theorem lap_reverse (F : Site → ℝ) (y x : Site) :
    lap (fun x => F (y - x)) x = lap F (y - x) := by
  simp only [lap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show y - (x + step k) = y - x - step k by abel,show y - (x - step k) = y - x + step k by abel]
  ring

theorem lap_shift (F : Site → ℝ) (x y : Site) :
    lap (fun y => F (y - x)) y = lap F (y - x) := by
  simp only [lap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show y + step k - x = y - x + step k by abel,show y - step k - x = y - x - step k by abel]

theorem lap_sum (F : Site → Site → ℝ) (g : Site →₀ ℝ) (x : Site) :
    lap (fun x => g.sum fun y b => b * F y x) x = g.sum fun y b => b * lap (F y) x := by
  simp only [lap,Finsupp.sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem green_charge (h : Threshold.BoundaryState β ν) (i j : Fin N) (f g : Site →₀ ℝ) :
    2 * green i ν f g = f.sum fun x a => a * g.sum fun y b => b * charge i j 1 ν (y-x) := by
  rw [green_eq (Current.signed h).2.1 h.stationary]
  simp only [Finsupp.mul_sum,Current.charge_one h]
  refine Finsupp.sum_congr fun x _ => Finsupp.sum_congr fun y _ => ?_
  ring

/-- Both Laplacians act on the two-point function. -/
theorem green_laplace (h : Threshold.BoundaryState β ν) (i j : Fin N) (f g : Site →₀ ℝ) :
    2 * green i ν (scalarLaplace f) (scalarLaplace g) =
      f.sum fun x a => a * g.sum fun y b => b * lap (lap (charge i j 1 ν)) (y-x) := by
  rw [green_charge h i j,Energy.sum_scalarLaplace]
  refine Finsupp.sum_congr fun x _ => ?_
  congr 1
  simp only [Energy.sum_scalarLaplace,lap_shift]
  rw [lap_sum fun y x => lap (charge i j 1 ν) (y-x)]
  simp only [lap_reverse]

theorem sum_abs_le (hf : ∀ x, |f x| ≤ cube r x) : ∑ x ∈ f.support, |f x| ≤ (2*r+1)^3 := by
  have hs : f.support ⊆ box r := fun x hx => by_contra fun h0 =>
    Finsupp.mem_support_iff.mp hx (abs_nonpos_iff.mp ((hf x).trans_eq
      (by rw [cube_apply,ite_eq_right h0])))
  refine (Finset.sum_le_sum fun x _ => (hf x).trans (?_ : cube r x ≤ 1)).trans ?_
  · rw [cube_apply]
    split_ifs <;> simp
  · rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans_eq ?_
    rw [Pressure.box_card]
    push_cast
    ring

/-- Two windows with the Laplacian at distance `t`. -/
theorem green_laplace_le (h : Threshold.BoundaryState β ν) (ht : 3 ≤ t)
    (hf : ∀ x, |f x| ≤ cube r x) (hg : ∀ x, |g x| ≤ cube r x)
    (hd : ∀ x ∈ f.support, ∀ y ∈ g.support, t ≤ rad (y-x)) :
    |green i ν (scalarLaplace f) (scalarLaplace g)| ≤
      (2*r+1)^6 * lap (lap (charge i j 1 ν)) (axis t) := by
  have hb := (Energy.base h i j).inserted
  have hK : 0 ≤ lap (lap (charge i j 1 ν)) (axis t) := hb.axis_nonneg (by omega)
  have h2 : |2 * green i ν (scalarLaplace f) (scalarLaplace g)| ≤
      (2*r+1)^6 * lap (lap (charge i j 1 ν)) (axis t) := by
    rw [green_laplace h i j]
    calc _ ≤ ∑ x ∈ f.support, |f x| * ∑ y ∈ g.support, |g y| *
          lap (lap (charge i j 1 ν)) (axis t) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
          rw [abs_mul]
          have hr := hd x hx y hy
          exact mul_le_mul_of_nonneg_left ((hb.dominated (by omega)).trans
            (hb.axis_antitone (by omega) hr)) (abs_nonneg _)
      _ = (∑ x ∈ f.support, |f x|) * (∑ y ∈ g.support, |g y|) *
          lap (lap (charge i j 1 ν)) (axis t) := by
          rw [← Finset.sum_mul,← Finset.sum_mul,mul_assoc]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hK
          refine (mul_le_mul (sum_abs_le hf) (sum_abs_le hg)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [abs_mul,abs_two] at h2
  linarith [abs_nonneg (green i ν (scalarLaplace f) (scalarLaplace g))]

theorem ht_le_rad (n : Normal) (x : Site) : |n.ht x| ≤ 2 * (rad x : ℤ) := by
  have h := n.bound x
  have hd : dist x 0 ≤ rad x := by
    refine (dist_pi_le_iff (by positivity)).mpr fun k => ?_
    rw [Int.dist_eq,Pi.zero_apply,Int.cast_zero,sub_zero]
    exact Radial.abs_le_rad x k
  have h2 : |((n.ht x : ℤ) : ℝ)| ≤ 2 * (rad x : ℝ) := h.trans (by linarith)
  exact_mod_cast h2

/-- The reflected norm across a gap. -/
theorem star_le (h : Threshold.BoundaryState β ν) (hn : IsFace n) (ht : 3 ≤ t)
    (hf : ∀ x, |f x| ≤ cube r x) (hr : ∀ x, |reflect n m f x| ≤ cube r x)
    (hd : Below n (m-t) f ∨ Above n (m+t) f) :
    green i ν (scalarLaplace f) (reflect n m (scalarLaplace f)) ≤
      (2*r+1)^6 * lap (lap (charge i j 1 ν)) (axis t) := by
  rw [laplace_reflect hn]
  refine (le_abs_self _).trans (green_laplace_le h ht hf hr fun x hx y hy => ?_)
  have hy' : n.mirror m y ∈ f.support := by
    rw [Finsupp.mem_support_iff] at hy ⊢
    rwa [reflect_apply] at hy
  have h1 := ht_le_rad n (y-x)
  rw [map_sub] at h1
  have h2 := n.ht_mirror m y
  have h3 := abs_le.mp h1
  rcases hd with hd | hd
  · have := hd x hx; have := hd _ hy'
    omega
  · have := hd x hx; have := hd _ hy'
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
