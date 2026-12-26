module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region

/-! Write the two signed tests as a sum of losses in complementary free subgraphs. -/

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

def kernel (x y : Site) := G (y-x)

theorem kernel_nonneg (x y : Site) : 0 ≤ kernel x y :=
  NonGaussian.Threshold.twoPoint_nonneg free_at_chi _

theorem kernel_comm (x y : Site) : kernel x y = kernel y x := by
  change spinTwoPoint ν (y-x) = spinTwoPoint ν (x-y)
  rw [← spinTwoPoint_neg (XY.freeState_stationary betaChi_pos.le) (y-x),neg_sub]

theorem pair_le (S : Finset Site) (x y : Site) : pair S x y ≤ kernel x y := by
  unfold pair freeResponse
  split_ifs with h
  · exact response_le_twoPoint free_at_chi le_rfl (Λ := S) ⟨x,h.1⟩ ⟨y,h.2⟩
  exact kernel_nonneg _ _

def mixed (S : Finset Site) (u w : Site → ℝ) (K : Site → Site → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ S, u x * w y * K x y

theorem test_eq (S : Finset Site) (p : Site → ℝ) (K : Site → Site → ℝ) :
    test S p K = mixed S p p K := by
  simp only [test,mixed,mul_sum,mul_assoc]

theorem test_signed (S : Finset Site) (u w : Site → ℝ) :
    test S (u-w) kernel = test S u kernel + test S w kernel - 2 * mixed S u w kernel := by
  have e : mixed S w u kernel = mixed S u w kernel := by
    unfold mixed
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [kernel_comm,mul_comm (w y)]
  rw [two_mul,← e]
  nth_rw 2 [e]
  simp only [test_eq,mixed,← sum_sub_distrib,← sum_add_distrib,Pi.sub_apply]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def loss (S D : Finset Site) (p : Site → ℝ) := test S p kernel - test S p (pair D)

theorem loss_ge {D : Finset Site} (hp : 0 ≤ p) {U V : Finset Site} (hu : U ⊆ S) (hv : V ⊆ S) :
    (∑ x ∈ U, ∑ y ∈ V, p x * p y * (kernel x y - pair D x y)) ≤ loss S D p := by
  have hn (x y : Site) : 0 ≤ p x * p y * (kernel x y - pair D x y) :=
    mul_nonneg (mul_nonneg (hp _) (hp _)) (sub_nonneg.mpr (pair_le D _ _))
  simp only [loss,test_eq,mixed,← sum_sub_distrib,← mul_sub]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun x _ _ =>
    sum_nonneg fun y _ => hn x y))
  exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hv fun y _ _ => hn x y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mask
end
