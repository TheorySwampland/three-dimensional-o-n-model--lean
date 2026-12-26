module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Test

/-! One positive source at the two endpoints and a negative source throughout the thickened plates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mask

open Finset Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField
open NonGaussian (twoPoint betaChi)
open NonGaussian.Bridge (freeResponse)
open NonGaussian.Bridge.Prediction (Side)
open Planar.Scaling.Endpoint (layer mirror)
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent)
open Moment (X)

variable {R : ℕ} {e : Side} {x y : Site}

open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Bridge (response_le_twoPoint)
open Bond (test)
variable {S U : Finset Site} {p : Site → ℝ} {c : ℝ}

def support (R : ℕ) := insert 0 (insert (sink R) (box (2*R)))

def ends (R : ℕ) (x : Site) : ℝ := (if x = 0 then 1 else 0) + if x = sink R then 1 else 0

def source (R : ℕ) (c : ℝ) (p : Site → ℝ) (x : Site) :=
  if x ∈ box (2*R) then c * p x else 0

theorem support_box (R : ℕ) : box (2*R) ⊆ support R :=
  fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx)

theorem ends_nonneg (R : ℕ) : 0 ≤ ends R := by
  intro x
  change 0 ≤ ends _ _
  unfold ends
  split_ifs <;> norm_num

theorem source_nonneg (R : ℕ) (hc : 0 ≤ c) (hp : 0 ≤ p) : 0 ≤ source R c p := by
  intro x
  exact ite_nonneg (mul_nonneg hc (hp x)) le_rfl

theorem ends_loss (R : ℕ) (D : Finset Site) :
    G (sink R) - pair D 0 (sink R) ≤ loss (support R) D (ends R) := by
  have h := loss_ge (D := D) (ends_nonneg R)
    (show {0} ⊆ support R by simp [support]) (show {sink R} ⊆ support R by simp [support])
  rw [sum_singleton, sum_singleton,kernel,sub_zero] at h
  refine le_trans ?_ h
  have hn : 0 ≤ G (sink R) - pair D 0 (sink R) := by
    simpa only [kernel,sub_zero] using sub_nonneg.mpr (pair_le D 0 (sink R))
  have h1 : 1 ≤ ends R 0 := by simp [ends]; split <;> simp
  have h2 : 1 ≤ ends R (sink R) := by simp [ends]; split <;> simp
  exact le_mul_of_one_le_left hn (one_le_mul_of_one_le_of_one_le h1 h2)

theorem paid (R : ℕ) (hc : 0 ≤ c) (hp : 0 ≤ p) {D E : Finset Site} (hd : Disjoint D E) :
    c^2 * retained R p D ≤ loss (support R) E (source R c p) := by
  have h := loss_ge (D := E) (source_nonneg R hc hp)
    ((inter_subset_left (s₂ := D)).trans (support_box R)) (support_box R)
  refine le_trans (le_of_eq ?_) h
  simp only [retained,weight,mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
  have hz : pair E x y = 0 := by
    rw [pair,freeResponse,dite_eq_right (fun he => disjoint_left.mp hd hx2 he.1)]
  rw [hz, sub_zero, kernel, source, source, ite_eq_left hx1, ite_eq_left hy]
  ring

theorem mixed_eq (R : ℕ) (p : Site → ℝ) (c : ℝ) :
    mixed (support R) (ends R) (source R c p) kernel =
      c * ∑ x ∈ box (2*R),p x * (G x + G (x - sink R)) := by
  rw [mixed,sum_comm,← sum_subset (support_box R) (by
    intro x _ hx
    exact sum_eq_zero fun y _ => by simp [source,hx])]
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have h0 : (0 : Site) ∈ support R := by simp [support]
  have hz : sink R ∈ support R := by simp [support]
  simp only [ends,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq',h0,hz,ite_true,
    kernel,sub_zero,source,hy]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mask
end
