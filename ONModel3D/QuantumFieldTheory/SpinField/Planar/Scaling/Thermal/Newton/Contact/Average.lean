module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Scale

/-! Average the two arms independently. A nearby endpoint costs
only the volume of its small cube times one full susceptibility row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical StatisticalMechanics.PhaseDiagram NonGaussian.Bridge
open scoped Classical

variable {R t N : ℕ} {x y z : Site}

def kernel (b : Band) (x y : Site) := spinTwoPoint (XY.freeState b) (y-x)

theorem kernel_nonneg (b : Band) (x y : Site) : 0 ≤ kernel b x y :=
  (input b).positive.twoPoint_nonneg _

theorem kernel_comm (b : Band) (x y : Site) : kernel b x y = kernel b y x := by
  simpa only [kernel,neg_sub] using spinTwoPoint_neg (input b).reflected.stationary (x-y)

def average (b : Band) (z : Site) (t : ℕ) (x : Site) :=
  (∑ v ∈ box (3*t), kernel b x (z+v)) / (box (3*t)).card

theorem average_nonneg (b : Band) (z : Site) (t : ℕ) (x : Site) : 0 ≤ average b z t x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => kernel_nonneg ..) (Nat.cast_nonneg _)

theorem room (hz : z ∈ box R) (hN : R + t ≤ N) (x : Site) (hx : x ∈ box t) :
    z+x ∈ box N :=
  mem_box_norm.mpr ((norm_add_le z x).trans
    ((add_le_add (mem_box_norm.mp hz) (mem_box_norm.mp hx)).trans
      (by exact_mod_cast hN)))

theorem mean_le_average (b : Band) (a : ↥(box N))
    (h : ∀ x ∈ box (3*t), z+x ∈ box N) :
    Linear.mean (nonneg b) 1 a z (3*t) ≤ average b z t a.val := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (Nat.cast_nonneg _)
  have hu := Arrival.response_le (nonneg b) (le_refl _) a (Arrival.place N z x)
  rw [Arrival.place_eq h x hx] at hu
  exact hu

theorem sum_average (b : Band) (hR : 1 ≤ R) (ht : 3 * t ≤ R) (hz : z ∈ box R) :
    (∑ x ∈ box R, average b z t x) ≤ 9 * slidingConstant * X b R := by
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hc : 0 < ((box (3*t)).card : ℝ) := by rw [Pressure.box_card]; positivity
  have hX : X b (3*R) ≤ 9 * slidingConstant * X b R := by
    have h := slide b hR (by omega : R ≤ 3*R)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    field_simp at h
    rw [show (3:ℝ)^2 = 9 by norm_num] at h
    exact h
  unfold average
  rw [← Finset.sum_div,Finset.sum_comm,div_le_iff₀' hc,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
  simp_rw [kernel_comm b _ (z+v)]
  refine le_trans (sum_spinTwoPoint_le (input b).positive.twoPoint_nonneg
    (n := 3*R) (x := z+v) ?_) hX
  intro x hx
  have hmem := room hz (by omega : R+3*t ≤ 2*R) _ hv
  refine mem_box_norm.mpr ((norm_sub_le ..).trans
    ((add_le_add (mem_box_norm.mp hx) (mem_box_norm.mp hmem)).trans ?_))
  exact_mod_cast (show R+2*R ≤ 3*R by omega)

def localCost (b : Band) (z : Site) (t : ℕ) (x y : Site) :=
  if x-z ∈ box (10*t) then kernel b x y else 0

theorem local_nonneg (b : Band) (z : Site) (t : ℕ) (x y : Site) :
    0 ≤ localCost b z t x y := ite_nonneg (kernel_nonneg ..) le_rfl

theorem local_sum (b : Band) (z : Site) (t : ℕ) (hR : 1 ≤ R) :
    (∑ x ∈ box R, ∑ y ∈ box R, localCost b z t x y) ≤
      (box (10*t)).card * (4 * slidingConstant * X b R) := by
  let S := (box R).filter fun x => x - z ∈ box (10*t)
  have hs : S.card ≤ (box (10*t)).card :=
    Finset.card_le_card_of_injOn (fun x => x-z)
      (fun _ hx => (Finset.mem_filter.mp hx).2) fun _ _ _ _ h => sub_left_injective h
  have hh := positive (in_band b.property) R
  have hc := slidingConstant_pos
  simp only [localCost,Finset.sum_ite_irrel,Finset.sum_const_zero,← Finset.sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul S _ _ fun _ hx => row b (Finset.mem_filter.mp hx).1 hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
end
