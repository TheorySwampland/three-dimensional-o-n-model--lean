module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy.Cosh
import Mathlib.Tactic

/-! On the good cap only the outermost layer can change the exponent
relative to the homogeneous model. For a free exterior component the
cost is controlled by the sum of its edge weights. Summing first over
these components avoids any dependence on their number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy

open Finset
open ExternalField (Profile axial unit)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)

variable {N : ℕ+} {β h : ℝ} {j : Fin N} {n r : ℕ} {K : Type} [Fintype K]
    {w : Profile N} {J : K → ↥(box r) → ℝ} {σ : Pattern N (box r)}

def linear (j : Fin N) (h : ℝ) (w : Profile N) (σ : Pattern N (box r)) : ℝ :=
  ∑ x : ↥(box r), ∑ i, (w x.val i - axial j h x.val i) * (σ x).val i

theorem action_eq (β : ℝ) (a j : Fin N) (h : ℝ) (n : ℕ) (w : Profile N)
    (J : K → ↥(box r) → ℝ) (σ : Pattern N (box r)) :
    action β a j n r w J σ =
      base β j h n r σ + (linear j h w σ + Wire.extra a J σ) := by
  unfold action base Wall.add Wire.action ExternalField.action ExternalField.source linear
  simp only [Pi.zero_apply,zero_mul,sub_zero,sub_mul,sum_sub_distrib]
  ring

private theorem coordinate (hg : σ ∈ good j n r) (x : ↥(box r)) (i : Fin N) (c : ℝ)
    (hc : rad x.val < r → c = 0) :
    |c * ((σ x).val i - (unit j).val i)| ≤ |c| * (1 / (n:ℝ)^40) := by
  rcases (mem_box_iff.mp x.property).lt_or_eq with hx|hx
  · simp [hc hx]
  rw [abs_mul,← Real.norm_eq_abs,← PiLp.sub_apply]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans
    (hg x (mem_filter.mpr ⟨mem_univ _,hx⟩))) (abs_nonneg _)

theorem extra_le (hd : Data β j h r w J) (hg : σ ∈ good j n r) (a : Fin N) :
    |Wire.extra a J σ - Wire.extra a J (fun _ => unit j)| ≤
      (box r).card * (6*β * (1 / (n:ℝ)^40)) := by
  unfold Wire.extra
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ k, ∑ x, J k x * (1 / (n:ℝ)^40) := by
      refine sum_le_sum fun k _ => (logcosh _ _).trans ?_
      rw [LeeYang.projection,LeeYang.projection,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
      rw [← mul_sub]
      simpa only [abs_of_nonneg (hd.nonneg k x)] using
        coordinate hg x a (J k x) (hd.support k x)
    _ ≤ ∑ _x : ↥(box r), 6*β * (1 / (n:ℝ)^40) := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hd.bound x) (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem linear_le (hd : Data β j h r w J) (hg : σ ∈ good j n r) :
    |linear j h w σ - linear (r := r) j h w (fun _ => unit j)| ≤
      (box r).card * (N.val * (6*β * (1 / (n:ℝ)^40))) := by
  unfold linear
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _x : ↥(box r), ∑ _i : Fin N, 6*β * (1 / (n:ℝ)^40) := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
      rw [← mul_sub]
      refine (coordinate hg x i _ (fun hx => by rw [hd.inner _ x.property hx,sub_self])).trans ?_
      exact mul_le_mul_of_nonneg_right (hd.field _ x.property i) (by positivity)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_coe,Fintype.card_fin,nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy
end
