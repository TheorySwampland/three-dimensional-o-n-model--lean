module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Balls along a segment

A segment is cut into equal parts. Slightly smaller balls around the
midpoints are separated, and together with small balls around the dividing
points they cover a neighbourhood of the segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint

open QFTInfra.Foundation

variable {p q : Point 2} {N : ℕ}

def point (p q : Point 2) (t : ℝ) : Point 2 := p + t • (q - p)

/-- Midpoint of the part with number i. -/
def middle (p q : Point 2) (N i : ℕ) : Point 2 := point p q ((2*(i:ℝ)+1)/(2*N))

/-- Dividing point with number i. -/
def divide (p q : Point 2) (N i : ℕ) : Point 2 := point p q ((i:ℝ)/N)

theorem dist_point (p q : Point 2) (s t : ℝ) :
    dist (point p q s) (point p q t) = |s - t| * ‖q - p‖ := by
  rw [dist_eq_norm,point,point,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]

theorem point_mem {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : point p q t ∈ segment ℝ p q := by
  rw [segment_eq_image']
  exact ⟨t,h,rfl⟩

theorem middle_mem {i : ℕ} (h : i < N) : middle p q N i ∈ segment ℝ p q := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt h
  have h' : (i:ℝ) + 1 ≤ N := by exact_mod_cast h
  refine point_mem ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  linarith only [h']

theorem middle_apart (hN : 0 < N) {i k : ℕ} (h : i ≠ k) :
    ‖q - p‖/N ≤ dist (middle p q N i) (middle p q N k) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hd : (2*(i:ℝ)+1)/(2*N) - (2*(k:ℝ)+1)/(2*N) = ((i:ℝ) - k)/N := by
    field_simp
    ring
  have h₁ : (1:ℝ) ≤ |(i:ℝ) - k| := by
    have h₂ : (1:ℤ) ≤ |(i:ℤ) - k| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast h))
    exact_mod_cast h₂
  rw [middle,middle,dist_point,hd,abs_div,abs_of_pos hN',div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) h₁) hN'.le

theorem cover (hpq : p ≠ q) (hN : 0 < N) {g : ℝ} (hg : 0 < g) :
    ∃ R τ : ℝ, 0 < R ∧ R < ‖q - p‖/(2*N) ∧ 0 < τ ∧ ∀ y : Point 2,
      (∃ c ∈ segment ℝ p q, dist y c ≤ τ) →
        (∃ i < N, y ∈ Metric.ball (middle p q N i) R) ∨
          ∃ i ≤ N, dist y (divide p q N i) ≤ g := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hl : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  let L := ‖q - p‖/N
  have hL : 0 < L := div_pos hl hN'
  have hL' : ‖q - p‖/(2*N) = L/2 := by unfold L; field_simp
  let u := min (g/2) (L/4)
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hu₁ : u ≤ g/2 := min_le_left _ _
  have hu₂ : u ≤ L/4 := min_le_right _ _
  refine ⟨L/2-u,u/2,by linarith only [hu₂,hL],by rw [hL']; linarith only [hu],by positivity,?_⟩
  rintro y ⟨c,hc,hy⟩
  rw [segment_eq_image'] at hc
  obtain ⟨t,ht,rfl⟩ := hc
  change dist y (point p q t) ≤ u/2 at hy
  obtain ⟨k,hk,hk₁,hk₂⟩ : ∃ k < N, (k:ℝ) ≤ t*N ∧ t*N ≤ k+1 := by
    by_cases h : ⌊t*N⌋₊ < N
    · exact ⟨_,h,Nat.floor_le (mul_nonneg ht.1 hN'.le),(Nat.lt_floor_add_one _).le⟩
    refine ⟨N-1,by omega,?_,?_⟩
    · have h₁ : (N:ℝ) ≤ ⌊t*N⌋₊ := by exact_mod_cast not_lt.mp h
      have h₂ := Nat.floor_le (mul_nonneg ht.1 hN'.le)
      have h₃ : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      linarith only [h₁,h₂,h₃]
    have h₁ : ((N-1:ℕ):ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
    rw [h₁]
    exact mul_le_of_le_one_left hN'.le ht.2
  have hscale (s v : ℝ) (h : (t - s)*N = v) : |t - s| * ‖q - p‖ = |v| * L := by
    rw [← h,abs_mul,abs_of_pos hN']
    unfold L
    field_simp
  let v := t*N - k
  have hv₀ : 0 ≤ v := sub_nonneg.mpr hk₁
  have hv₁ : v ≤ 1 := by unfold v; linarith only [hk₂]
  have d₀ : dist (point p q t) (divide p q N k) = v * L := by
    rw [divide,dist_point,hscale _ v (by unfold v; field_simp),abs_of_nonneg hv₀]
  have d₁ : dist (point p q t) (divide p q N (k+1)) = (1-v) * L := by
    rw [divide,dist_point,hscale _ (v-1) (by unfold v; push_cast; field_simp; ring),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hv₁)]
  have d₂ : dist (point p q t) (middle p q N k) = |v-1/2| * L := by
    rw [middle,dist_point,hscale _ (v-1/2) (by unfold v; field_simp; ring)]
  by_cases h : |v-1/2| * L < L/2 - 3*u/2
  · refine Or.inl ⟨k,hk,Metric.mem_ball.mpr ?_⟩
    have := dist_triangle y (point p q t) (middle p q N k)
    rw [d₂] at this
    linarith only [this,h,hy]
  have h := not_lt.mp h
  rcases le_total v (1/2) with hv|hv
  · refine Or.inr ⟨k,hk.le,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hv)] at h
    have := dist_triangle y (point p q t) (divide p q N k)
    rw [d₀] at this
    linarith only [this,h,hy,hu₁]
  refine Or.inr ⟨k+1,hk,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hv)] at h
  have := dist_triangle y (point p q t) (divide p q N (k+1))
  rw [d₁] at this
  linarith only [this,h,hy,hu₁]

/-- The smaller balls have disjoint closures. -/
theorem separated (hN : 0 < N) {R : ℝ} (hR : R < ‖q - p‖/(2*N)) {i k : ℕ} (h : i ≠ k) :
    Disjoint (closure (Metric.ball (middle p q N i) R))
      (closure (Metric.ball (middle p q N k) R)) := by
  refine (Metric.closedBall_disjoint_closedBall (lt_of_lt_of_le ?_ (middle_apart hN h))).mono
    Metric.closure_ball_subset_closedBall Metric.closure_ball_subset_closedBall
  have he : ‖q - p‖/N = 2*(‖q - p‖/(2*N)) := by
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    field_simp
  rw [he]
  linarith only [hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint
end
