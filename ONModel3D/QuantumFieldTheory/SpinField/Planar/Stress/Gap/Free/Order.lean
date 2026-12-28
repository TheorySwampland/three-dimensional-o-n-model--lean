module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-!
# Polynomial control near the exceptional translated positions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}

def OrderAt (f : Space → ℝ) (x : Space) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[≠] x, |f y| ≤ C * dist y x ^ (-b)

theorem OrderAt.small (h : OrderAt f x b) (hb : b < 1) :
    SmallAt (fun t => |f t|) x := by
  obtain ⟨C,_,hc⟩ := h
  have hn : Tendsto (fun t => dist t x) (𝓝[≠] x) (𝓝 0) := by
    have hu : Tendsto (fun t => t) (𝓝[≠] x) (𝓝 x) := nhdsWithin_le_nhds
    simpa only [dist_self] using hu.dist (tendsto_const_nhds (x := x))
  have hu := (Real.continuousAt_rpow_const 0 _ (Or.inr (sub_pos.mpr hb).le)).tendsto
  rw [Real.zero_rpow (sub_pos.mpr hb).ne'] at hu
  have ht := (hu.comp hn).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg dist_nonneg
    (abs_nonneg _)) ?_ ht
  filter_upwards [hc,self_mem_nhdsWithin] with t htn htx
  have hp : 0 < dist t x := dist_pos.mpr htx
  refine (mul_le_mul_of_nonneg_left htn hp.le).trans_eq ?_
  simp only [Function.comp_apply,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one]
  ring

theorem SmallAt.of_shift (h : SmallAt (fun t => f (x+t)) 0) : SmallAt f x := by
  have hu : Isometry (fun t : Space => t-x) :=
    Isometry.of_dist_eq fun u v => by simp [dist_eq_norm]
  have h' : SmallAt (fun t => f (x+t)) (x-x) := by rwa [sub_self]
  have ht := h'.isometry (x := x) hu
  simpa only [add_sub_cancel] using ht

theorem OrderAt.radius (h : OrderAt f x b) (S : Finset Space) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z : Space, 0 < ‖z‖ → ‖z‖ < 2*r →
      x+z ∉ S ∧ |f (x+z)| ≤ C * ‖z‖^(-b) := by
  classical
  obtain ⟨C,hC,hf⟩ := h
  have hs : ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
    have hx : x ∉ S.erase x := Finset.notMem_erase _ _
    have hu := (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds hx
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hu]
      with y hy hys
    exact fun h => hys (Finset.mem_erase.mpr ⟨hy,h⟩)
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhdsWithin_iff.mp (hs.and hf)
  refine ⟨r/2,C,half_pos hr,hC,fun z hz hz' => ?_⟩
  have he : dist (x+z) x = ‖z‖ := by simp [dist_eq_norm]
  have ht : x+z ∈ Metric.ball x r ∩ ({x} : Set Space)ᶜ :=
    ⟨Metric.mem_ball.mpr (he.trans_lt (by linarith)),dist_pos.mp (hz.trans_eq he.symm)⟩
  have hp : x+z ∉ S ∧ |f (x+z)| ≤ C * dist (x+z) x ^ (-b) := hu ht
  rwa [he] at hp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
