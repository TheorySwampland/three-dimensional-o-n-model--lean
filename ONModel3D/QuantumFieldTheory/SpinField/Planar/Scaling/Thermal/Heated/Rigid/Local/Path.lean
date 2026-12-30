module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A fixed positive even step is enough to transport a reading
to the inner annulus. Maximize it after subtracting a multiple
of the coordinate distance to the fixed leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

open Finset

def vector (j : Fin 3) (r : ℕ) : Site := Pi.single j (r : ℤ)

def length (x y : Site) := ∑ i, |(x i:ℝ) - y i|

variable {x y : Site} {d ε η : ℝ} {r R n : ℕ}

theorem vector_norm (j : Fin 3) (r : ℕ) : ‖vector j r‖ = (r:ℝ) := by
  simp [vector,Pi.norm_single]

private theorem length_le (hx : x ∈ box R) (hy : y ∈ box R) :
    length x y ≤ 6*R := by
  refine (sum_le_sum (g := fun _ => 2*(R:ℝ)) fun i _ => ?_).trans_eq (by simp; ring)
  have h := (norm_le_pi_norm (x-y) i).trans (mem_box_norm.mp (sub_mem_double_box hx hy))
  simpa [Int.norm_eq_abs] using h

private theorem advance (hx : x ∈ box R) (hy : y ∈ box R) (hd : 0 < d)
    (hr : 2*(r:ℝ) ≤ d) (hu : 2*d ≤ ‖x-y‖) :
    ∃ z ∈ box R, d ≤ ‖z-y‖ ∧ length x y = length z y + 2*r ∧
      ∃ j, z = x + vector j (2*r) ∨ x = z + vector j (2*r) := by
  obtain ⟨j,hj⟩ : ∃ j, d < |(x j:ℝ) - y j| := by
    by_contra h
    push Not at h
    have hh : ‖x-y‖ ≤ d := (pi_norm_le_iff_of_nonneg hd.le).mpr fun i => by
      simpa [Int.norm_eq_abs] using h i
    linarith only [hd,hu,hh]
  have coord (x : Site) (h : x ∈ box R) : -(R:ℝ) ≤ x j ∧ (x j:ℝ) ≤ R := by
    have ha := (norm_le_pi_norm x j).trans (mem_box_norm.mp h)
    rwa [Int.norm_eq_abs,abs_le] at ha
  obtain ⟨ha,hb⟩ := coord x hx
  obtain ⟨hc,he⟩ := coord y hy
  have hr₀ : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  obtain ⟨z,hz,hb',hc'⟩ : ∃ z : Site,
      (z = x + vector j (2*r) ∨ x = z + vector j (2*r)) ∧
      |(z j:ℝ)| ≤ R ∧ |(x j:ℝ) - y j| = |(z j:ℝ) - y j| + 2*r := by
    rcases lt_abs.mp hj with h|h
    · refine ⟨x - vector j (2*r),.inr (sub_add_cancel _ _).symm,?_⟩
      simp only [vector,Pi.sub_apply,Pi.single_eq_same,Int.cast_sub]
      push_cast
      refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
      rw [abs_of_pos (by linarith),abs_of_pos (by linarith)]
      ring
    refine ⟨x + vector j (2*r),.inl rfl,?_⟩
    simp only [vector,Pi.add_apply,Pi.single_eq_same,Int.cast_add]
    push_cast
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    rw [abs_of_neg (by linarith),abs_of_neg (by linarith)]
    ring
  have hu' (i) (hi : i ≠ j) : z i = x i := by
    rcases hz with h|h <;> simp [h,vector,Pi.single_eq_of_ne hi]
  refine ⟨z,?_,?_,?_,j,hz⟩
  · refine mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_)
    by_cases hi : i = j
    · rwa [hi,Int.norm_eq_abs]
    rw [hu' _ hi]
    exact (norm_le_pi_norm x i).trans (mem_box_norm.mp hx)
  · have ha' : ‖x-z‖ = 2*(r:ℝ) := by
      rcases hz with h|h
      · rw [h,show x-(x+vector j (2*r)) = -vector j (2*r) by abel,norm_neg,vector_norm]
        push_cast
        rfl
      rw [h,add_sub_cancel_left,vector_norm]
      push_cast
      rfl
    have hh := dist_triangle x z y
    simp only [dist_eq_norm] at hh
    linarith only [hh,ha',hr,hu]
  rw [length,length,← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ
    (fun i => |(z i:ℝ) - y i|) (mem_univ j),hc',← add_assoc]
  refine congrArg (· + 2*(r:ℝ)) (congrArg (· + |(z j:ℝ) - y j|) ?_)
  exact sum_congr rfl fun i hi => by rw [hu' i (ne_of_mem_erase hi)]

theorem path {f : Site → ℝ} (hx : x ∈ box R) (hy : y ∈ box R)
    (hn : 0 < n) (hd : 0 < d) (hε : 0 < ε) (hg : d ≤ ‖x-y‖)
    (hη : ∀ z ∈ box R, d ≤ ‖z-y‖ → ‖z-y‖ ≤ 2*d → |f z| ≤ η)
    (hp : 0 < r) (hr : 2*(r:ℝ) ≤ d)
    (h : ∀ z ∈ box R, d ≤ ‖z-y‖ → ∀ j : Fin 3,
      |f (z + vector j (2*r)) - f z| ≤ ε * r / n) :
    |f x| ≤ η + ε * (6*R) / n := by
  classical
  let S := (box R).filter fun z => d ≤ ‖z-y‖
  let H (z : Site) := |f z| - ε * length z y / n
  have hx' : x ∈ S := mem_filter.mpr ⟨hx,hg⟩
  obtain ⟨u,hu,hu'⟩ := exists_max_image S H ⟨x,hx'⟩
  have hv := mem_filter.mp hu
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm : ‖u-y‖ ≤ 2*d := by
    by_contra! hh
    obtain ⟨z,hz,h₀,h₁,j,hj⟩ := advance hv.1 hy hd hr hh.le
    have ha : |f u-f z| ≤ ε * r / n := by
      rcases hj with he|he
      · rw [abs_sub_comm,he]
        exact h _ hv.1 hv.2 j
      rw [he]
      exact h _ hz h₀ j
    have hb := hu' z (mem_filter.mpr ⟨hz,h₀⟩)
    unfold H at hb
    rw [h₁,mul_add,add_div,show ε*(2*r)/n=2*(ε*r/n) by ring] at hb
    have hc : 0 < ε*r/n := by positivity
    linarith only [hb,hc,(abs_sub_abs_le_abs_sub (f u) (f z)).trans ha]
  have ht := hu' x hx'
  unfold H at ht
  have hl : 0 ≤ length u y := sum_nonneg fun _ _ => abs_nonneg _
  have hc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (length_le hx hy)
    hε.le) hn'.le
  linarith only [ht,hη u hv.1 hv.2 hm,hc,show 0 ≤ ε * length u y / n by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
