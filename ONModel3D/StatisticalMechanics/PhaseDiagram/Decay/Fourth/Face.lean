module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Star
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Replace

/-! Lattice planes separating two physical half spaces, summable/double.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open Filter
open Infrared (step scalarLaplace)
open Radial (rad)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {f : Site →₀ ℝ} {n : Normal} {m t : ℤ}

theorem normal_axis {v : Fin 3 → ℤ} (p : Fin 3) (hp : v p = 1 ∨ v p = -1)
    (h : ∀ q, q ≠ p → v q = 0) : ∃ n : Normal, IsFace n ∧ ∃ s c : ℤ, (s = 1 ∨ s = -1) ∧
      1 ≤ c ∧ c ≤ 2 ∧ ∀ x : Site, s * n.ht x = c * ∑ i, v i * x i := by
  refine ⟨.axis p,.axis p,v p,2,hp,by norm_num,le_rfl,fun x => ?_⟩
  rw [Finset.sum_eq_single p (fun q _ hq => by rw [h q hq,zero_mul]) (by simp),Normal.axis_ht]
  ring

theorem normal_diag {v : Fin 3 → ℤ} (p q : Fin 3) (hpq : p ≠ q) (hp : v p = 1 ∨ v p = -1)
    (hq : v q = 1 ∨ v q = -1) (h : ∀ r, r ≠ p → r ≠ q → v r = 0) :
    ∃ n : Normal, IsFace n ∧ ∃ s c : ℤ, (s = 1 ∨ s = -1) ∧
      1 ≤ c ∧ c ≤ 2 ∧ ∀ x : Site, s * n.ht x = c * ∑ i, v i * x i := by
  have he : v p * v q = 1 ∨ v p * v q = -1 := by
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp,hq]
  have h2 : v p * v p = 1 := by rcases hp with hp | hp <;> simp [hp]
  refine ⟨.diag p q hpq _ he,.diag p q hpq _ he,v p,1,hp,le_rfl,by norm_num,fun x => ?_⟩
  rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
    (fun r _ hr => by rw [h r hr.1 hr.2,zero_mul]),Normal.diag_ht]
  linear_combination (v q * x q) * h2

theorem exists_face {v : Fin 3 → ℤ} (hv : IsNormal v) : ∃ n : Normal, IsFace n ∧
    ∃ s c : ℤ, (s = 1 ∨ s = -1) ∧ 1 ≤ c ∧ c ≤ 2 ∧
      ∀ x : Site, s * n.ht x = c * ∑ i, v i * x i := by
  obtain ⟨h1,h2,i,hi⟩ := hv
  have hb (q : Fin 3) : v q = 0 ∨ v q = 1 ∨ v q = -1 := by
    have := abs_le.mp (h1 q)
    omega
  have key (p q : Fin 3) (hpq : p ≠ q) (hc : ∀ r, r ≠ p → r ≠ q → r = i) :
      ∃ n : Normal, IsFace n ∧ ∃ s c : ℤ, (s = 1 ∨ s = -1) ∧ 1 ≤ c ∧ c ≤ 2 ∧
        ∀ x : Site, s * n.ht x = c * ∑ i, v i * x i := by
    rcases hb p with h0 | h0
    · rcases hb q with h3 | h3
      · refine absurd (funext fun r => ?_) h2
        by_cases hp : r = p
        · rw [hp,h0]; rfl
        by_cases hq : r = q
        · rw [hq,h3]; rfl
        rw [hc r hp hq,hi]; rfl
      · refine normal_axis q h3 fun r hr => ?_
        by_cases hp : r = p
        · rw [hp,h0]
        · rw [hc r hp hr,hi]
    · rcases hb q with h3 | h3
      · refine normal_axis p h0 fun r hr => ?_
        by_cases hq : r = q
        · rw [hq,h3]
        · rw [hc r hr hq,hi]
      · exact normal_diag p q hpq h0 h3 fun r hp hq => by rw [hc r hp hq,hi]
  fin_cases i
  · exact key 1 2 (by decide) (by decide)
  · exact key 0 2 (by decide) (by decide)
  · exact key 0 1 (by decide) (by decide)

theorem ht_step (n : Normal) (k : Fin 3) : |n.ht (step k)| ≤ 2 := by
  have := ht_le_rad n (step k)
  rwa [Radial.rad_step] at this

/-- The lattice Laplacian enlarges the support by one step. -/
theorem laplace_support {A : Site → Prop} (h : ∀ x ∈ f.support, ∀ k,
    A x ∧ A (x + -step k) ∧ A (x + step k)) : ∀ x ∈ (scalarLaplace f).support, A x := by
  intro x hx
  by_contra hA
  refine Finsupp.mem_support_iff.mp hx ?_
  have h0 : f x = 0 := by_contra fun h1 => hA (h x (Finsupp.mem_support_iff.mpr h1) 0).1
  have h2 (k : Fin 3) : f (x + step k) = 0 := by_contra fun h1 => hA (by
    have := (h _ (Finsupp.mem_support_iff.mpr h1) k).2.1
    rwa [add_neg_cancel_right] at this)
  have h3 (k : Fin 3) : f (x + -step k) = 0 := by_contra fun h1 => hA (by
    have := (h _ (Finsupp.mem_support_iff.mpr h1) k).2.2
    rwa [neg_add_cancel_right] at this)
  rw [sum_neighbour,h0]
  simp only [h2,h3]
  simp

theorem Below.laplace (ht : 2 ≤ t) (h : Below n (m-t) f) : Below n m (scalarLaplace f) :=
  laplace_support fun x hx k => by
    have h1 := h x hx
    have h2 := abs_le.mp (ht_step n k)
    simp only [map_add,map_neg]
    omega

theorem Above.laplace (ht : 2 ≤ t) (h : Above n (m+t) f) : Above n m (scalarLaplace f) :=
  laplace_support fun x hx k => by
    have h1 := h x hx
    have h2 := abs_le.mp (ht_step n k)
    simp only [map_add,map_neg]
    omega

theorem rad_mirror_le (n : Normal) (m : ℤ) (x : Site) :
    (rad (n.mirror m x) : ℤ) ≤ 3 * rad x + |m| := by
  have hv : rad n.v ≤ 1 := by
    rw [Radial.rad_le_iff]
    intro k
    have h1 : dist (n.v k) 0 ≤ 1 := (dist_le_pi_dist n.v 0 k).trans_eq n.unit
    rw [Int.dist_eq,Int.cast_zero,sub_zero] at h1
    have h2 : |n.v k| ≤ 1 := by exact_mod_cast h1
    rw [Int.abs_eq_natAbs] at h2
    omega
  have h1 := ht_le_rad n x
  have h3 : ∀ k, |(n.mirror m x) k| ≤ 3 * rad x + |m| := by
    intro k
    simp only [Normal.mirror,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h4 : |x k| ≤ rad x := by
      have := Radial.natAbs_le_rad x k
      rw [Int.abs_eq_natAbs]
      omega
    have h5 : |n.v k| ≤ 1 := by
      have := (Radial.natAbs_le_rad n.v k).trans hv
      rw [Int.abs_eq_natAbs]
      omega
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h6 : |m - n.ht x| ≤ |m| + 2 * rad x := (abs_sub _ _).trans (by linarith)
    have h7 := mul_le_mul h6 h5 (abs_nonneg _) (by positivity)
    linarith
  obtain ⟨k,hk⟩ := Radial.exists_rad (n.mirror m x)
  have := h3 k
  rw [Int.abs_eq_natAbs] at this
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
