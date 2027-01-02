module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three physical distances determine a point of the thin annulus to within thirty-five mesh units. The Euclidean square bound retains the required constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open Refined.Cell (envelope)
open Refined.Section (Axis axis_norm)
open Refined.Congruence (Pencil)

variable {d e : ℂ} {t a : ℝ} {σ : Bool}

theorem direct (hn : Narrow b i o) (hx : x ∈ T) (hy : y ∈ T) (σ : Bool) :
    dist (move c b σ x) (move c b σ y) ≤ 101/100*dist x y := by
  cases σ
  · exact le_mul_of_one_le_left dist_nonneg (by norm_num)
  exact hn.tight hx hy

theorem undo (hn : Narrow b i o) (hx : x ∈ T) (hy : y ∈ T) (σ : Bool) :
    dist x y ≤ 101/100*dist (move c b σ x) (move c b σ y) := by
  cases σ
  · exact le_mul_of_one_le_left dist_nonneg (by norm_num)
  have h := hn.tight (hn.image_mem hx) (hn.image_mem hy)
  rwa [Disk.circle_twice c hn.positive,Disk.circle_twice c hn.positive] at h

theorem central (c : ℂ) (b : ℝ) : axis c b 0 = c := by simp [axis,delta]

theorem square (hs : 0 < s) (hx : dist x d ≤ t) (hy : dist y d ≤ t)
    (hd : |dist x d - dist y d| ≤ 4*s) :
    |dist x d ^ 2 - dist y d ^ 2| ≤ 4*s*(2*t) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg),mul_comm]
  exact mul_le_mul hd (by linarith only [hx,hy]) (add_nonneg dist_nonneg dist_nonneg)
    (by positivity)

theorem coordinates (hn : Narrow b i o) (hx : x ∈ T) (hy : y ∈ T) (hs : 0 < s)
    (h₀ : |dist x (axis c b 0) - dist y (axis c b 0)| ≤ 4*s)
    (h₁ : |dist x (axis c b 6) - dist y (axis c b 6)| ≤ 4*s)
    (h₂ : |dist x (axis c b (6*Complex.I)) - dist y (axis c b (6*Complex.I))| ≤ 4*s) :
    dist x y ≤ 35*s := by
  rw [central] at h₀
  have hi := abs_le.mp (square hs (hn.bound hx).2.le (hn.bound hy).2.le h₀)
  have hw {d : ℂ} (hd : Axis d)
      (he : |dist x (axis c b d) - dist y (axis c b d)| ≤ 4*s) :=
    abs_le.mp (square hs (hn.near hx hd).2.le (hn.near hy hd).2.le he)
  have hj := hw (.inr (.inl rfl)) h₁
  have hk := hw (.inr (.inr rfl)) h₂
  have hb := hn.positive
  have ht := mul_pos hs hb
  norm_num [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,axis,delta,
    Complex.smul_re,Complex.smul_im,upper] at hi hj hk
  have hr : |x.re-y.re| ≤ 49/2*s := by
    rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_left₀ hb).mp <;> linarith only [hi,hj,ht]
  have hm : |x.im-y.im| ≤ 49/2*s := by
    rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_left₀ hb).mp <;> linarith only [hi,hk,ht]
  have hr' := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hm' := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hr' hm'
  rw [← sq_le_sq₀ dist_nonneg (show 0 ≤ 35*s by positivity),dist_eq_norm,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linarith only [hr',hm',sq_nonneg s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
