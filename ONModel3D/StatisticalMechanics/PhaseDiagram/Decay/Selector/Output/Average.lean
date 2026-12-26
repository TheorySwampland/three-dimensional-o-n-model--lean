module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Near

/-! Averages against the compact lattice probability. Jensen's inequality
allows the near contribution of the smoothed covariance to be estimated using
only the squared ordinary covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Ratio.Far (seed seed_nonneg seed_le sum_seed)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open scoped Classical ENNReal Topology


variable {r R T : ℕ} {f g : Site → ℝ} {c δ : ℝ}

/-- Average at radius `r`. -/
def avg (r : ℕ) (f : Site → ℝ) := ∑ x ∈ box r, seed r x * f x

theorem avg_const (r : ℕ) (c : ℝ) : avg r (fun _ => c) = c := by
  rw [avg, ← sum_mul, sum_seed subset_rfl, one_mul]

theorem avg_mul (r : ℕ) (f : Site → ℝ) (c : ℝ) :
    avg r (fun x => c * f x) = c * avg r f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_le (h : ∀ x ∈ box r, f x ≤ g x) : avg r f ≤ avg r g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (seed_nonneg _ _)

theorem avg_le_const (h : ∀ x ∈ box r, f x ≤ c) : avg r f ≤ c :=
  (avg_le h).trans_eq (avg_const r c)

theorem avg_close (h : ∀ x ∈ box r, |f x - c| ≤ δ) : |avg r f - c| ≤ δ := by
  rw [abs_le, sub_le_iff_le_add, le_sub_iff_add_le]
  exact ⟨(avg_const _ _).symm.trans_le (avg_le fun x hx => by linarith [(abs_le.mp (h x hx)).1]),
    avg_le_const fun x hx => by linarith [(abs_le.mp (h x hx)).2]⟩

theorem avg_square (r : ℕ) (f : Site → ℝ) : avg r f ^ 2 ≤ avg r (fun x => f x ^ 2) := by
  have h1 (x) := mul_le_mul_of_nonneg_left (show 2 * avg r f * f x ≤ f x ^ 2 + avg r f ^ 2 by
    nlinarith [sq_nonneg (f x - avg r f)]) (seed_nonneg r x)
  have h2 : avg r (fun x => 2 * avg r f * f x) ≤ avg r (fun x => f x ^ 2 + avg r f ^ 2) :=
    sum_le_sum fun x _ => h1 x
  rw [avg_mul] at h2
  have h3 : avg r (fun x => f x ^ 2 + avg r f ^ 2) = avg r (fun x => f x ^ 2) + avg r f ^ 2 := by
    rw [← avg_const r (avg r f ^ 2)]
    simp only [avg, mul_add, sum_add_distrib, ← sum_mul, sum_seed subset_rfl, one_mul]
  rw [h3] at h2
  nlinarith

theorem sum_avg (r : ℕ) (S : Finset Site) (F : Site → Site → ℝ) :
    ∑ x ∈ S, avg r (F x) = avg r (fun y => ∑ x ∈ S, F x y) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_bound (hR : 0 < R) (hf : ∀ x, 0 ≤ f x) :
    avg R f ≤ 64 / (R : ℝ) ^ 3 * ∑ x ∈ box R, f x := by
  rw [avg, mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity)).mpr (seed_le R x)) (hf x)

theorem sum_shift (hr : r ≤ T) (hf : ∀ x, 0 ≤ f x) {u v : Site}
    (hu : u ∈ box r) (hv : v ∈ box r) :
    ∑ x ∈ box T, f (x + v - u) ≤ ∑ z ∈ box (3 * T), f z := by
  rw [← sum_image (s := box T) (g := fun x => x + v - u) (f := f)
    fun _ _ _ _ h => add_right_cancel (sub_left_injective h)]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hf z
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  rw [Pressure.box_mem_iff] at hx hu hv ⊢
  intro k
  simp only [Pi.sub_apply, Pi.add_apply]
  have := hx k
  have := hu k
  have := hv k
  omega

theorem sum_smoothed (hr : r ≤ T) (f : Site → ℝ) :
    ∑ x ∈ box T, avg r (fun u => avg r (fun v => f (x + v - u))) ^ 2 ≤
      ∑ z ∈ box (3 * T), f z ^ 2 := by
  refine (sum_le_sum (g := fun x => avg r (fun u => avg r (fun v => f (x + v - u) ^ 2)))
    fun x _ => (avg_square _ _).trans (avg_le fun u _ => avg_square _ _)).trans ?_
  rw [sum_avg]
  refine avg_le_const fun u hu => ?_
  rw [sum_avg]
  exact avg_le_const fun v hv => sum_shift hr (f := fun z => f z ^ 2) (fun _ => sq_nonneg _) hu hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
