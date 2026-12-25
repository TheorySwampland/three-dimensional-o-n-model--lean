module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Cut

/-! Summation by parts twice bounds the truncated second moment of the inserted
kernel at all scales, and coercivity then gives the summable energies of
summable/laplacian.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter
open Infrared (step scalarLaplace)
open Radial (rad lap moment excess Coercive)
open scoped Topology

variable {G : Site → ℝ}

theorem lap_outer {F : Site → ℝ} {r : ℕ} (h : ∀ x, r < rad x → F x = 0) {x : Site}
    (hx : r + 1 < rad x) : lap F x = 0 := by
  simp only [lap]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h3 := Radial.rad_le_add_step x k
  have h4 := Radial.rad_le_sub_step x k
  rw [h x (by omega),h (x + step k) (by omega),h (x - step k) (by omega)]
  simp

/-- Summation by parts on a finite box. -/
theorem sum_lap (F u : Site → ℝ) {r : ℕ} (h : ∀ x, r < rad x → F x = 0) :
    ∑ x ∈ box r, F x * lap u x = ∑ x ∈ box (r+1), lap F x * u x := by
  classical
  have hF (x : Site) (hx : F x ≠ 0) : x ∈ box r := by
    by_contra hc
    exact hx (h x (not_le.mp fun hl => hc (Radial.mem_box_iff.mpr hl)))
  let g : Site →₀ ℝ := Finsupp.onFinset (box r) F hF
  have hg : (scalarLaplace g : Site → ℝ) = lap F := by
    funext x
    rfl
  have h0 := sum_scalarLaplace g u
  have h1 : (g.sum fun y b => b * lap u y) = ∑ x ∈ box r, F x * lap u x :=
    Finsupp.sum_of_support_subset g Finsupp.support_onFinset_subset _ (by simp)
  have h2 : ((scalarLaplace g).sum fun y b => b * u y) = ∑ x ∈ box (r+1), lap F x * u x := by
    rw [Finsupp.sum_of_support_subset (scalarLaplace g) (s := box (r+1)) (fun x hx => ?_) _ (by simp)]
    · exact Finset.sum_congr rfl fun x _ => by rw [hg]
    · refine Radial.mem_box_iff.mpr (not_lt.mp fun hl => Finsupp.mem_support_iff.mp hx ?_)
      rw [hg]
      exact lap_outer h hl
  rw [← h1,← h2,h0]

theorem moment_parts (G : Site → ℝ) (j : ℕ) : moment G j =
    ∑ x ∈ box (2^(j+1)+2), lap (lap (cut (2^j))) x * G x := by
  have h (x : Site) (hx : 2^(j+1) < rad x) : cut (2^j) x = 0 := by
    have := cut_outer (r := 2^j) (by positivity) (x := x) (by rwa [pow_succ,mul_comm] at hx)
    simpa using this
  rw [moment]
  have h1 := sum_lap (cut (2^j)) (lap G) h
  have h2 := sum_lap (lap (cut (2^j))) G (r := 2^(j+1)+1) fun x hx => lap_outer h hx
  rw [← h2,← h1]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The truncated moments are bounded, summable/laplacian.md before (4). -/
theorem Base.moment_bounded (h : Base 0 G) {C : ℝ}
    (hC : ∀ t : ℕ, 1 ≤ t → G (Decay.axis t) ≤ C / t) : ∃ A, ∀ j, |moment G j| ≤ A := by
  obtain ⟨M,hM0,hM⟩ := cut_bound
  have hC0 : 0 ≤ C := by simpa using (h.axis_nonneg (t := 1) (by omega)).trans (hC 1 le_rfl)
  refine ⟨∑ j ∈ Finset.range 3, |moment G j| + 1000 * C * M,fun j => ?_⟩
  have hS : 0 ≤ ∑ j ∈ Finset.range 3, |moment G j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases lt_or_ge j 3 with hj | hj
  · have := Finset.single_le_sum (f := fun j => |moment G j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hj)
    have h2 : 0 ≤ 1000 * C * M := by positivity
    exact this.trans (le_add_of_nonneg_right h2)
  set R := 2^j
  have hR : 8 ≤ R := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  have hR0 : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR8 : (8:ℝ) ≤ R := by exact_mod_cast hR
  have hterm (x : Site) : |lap (lap (cut (2^j))) x * G x| ≤ M / (R:ℝ)^2 * (8 * C / R) := by
    have hc : ((2:ℝ)^j) = R := by simp [R]
    rw [hc]
    by_cases hx : 2 * ((rad x : ℝ) + 2) ≤ R
    · rw [cut_inner hR0 hx,zero_mul,abs_zero]
      positivity
    · push Not at hx
      have hx1 : 1 ≤ rad x := by
        have : (0:ℝ) < rad x := by linarith
        exact_mod_cast this
      have hx0 : (0:ℝ) < rad x := by exact_mod_cast hx1
      rw [abs_mul]
      refine mul_le_mul (hM R hR0 x) ((h.dominated (by omega)).trans ((hC _ hx1).trans ?_))
        (abs_nonneg _) (by positivity)
      rw [div_le_div_iff₀ hx0 hR0]
      nlinarith
  rw [moment_parts]
  have h1 : |∑ x ∈ box (2^(j+1)+2), lap (lap (cut (2^j))) x * G x| ≤
      ((box (2^(j+1)+2)).card : ℝ) * (M / (R:ℝ)^2 * (8 * C / R)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
  have h2 : ((box (2^(j+1)+2)).card : ℝ) ≤ 125 * (R:ℝ)^3 := by
    rw [Radial.card_box]
    have hc : ((2^(j+1)+2 : ℕ) : ℝ) = 2 * R + 2 := by simp [R,pow_succ,mul_comm]
    rw [hc]
    calc (2*(2*(R:ℝ)+2)+1)^3 ≤ (5*(R:ℝ))^3 := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ _ := h1
    _ ≤ 125 * (R:ℝ)^3 * (M / (R:ℝ)^2 * (8 * C / R)) := by gcongr
    _ = 1000 * C * M := by field_simp; ring
    _ ≤ _ := le_add_of_nonneg_left hS

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
