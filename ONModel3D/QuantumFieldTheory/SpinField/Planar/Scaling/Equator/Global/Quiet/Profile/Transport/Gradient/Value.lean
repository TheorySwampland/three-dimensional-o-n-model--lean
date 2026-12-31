module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exponential bound for the actual point sensor is uniform
in its center, in the volume and in the background source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed.Gap
open QFTInfra.Foundation (Point)
open Insertion

structure Value (ν : ProbabilityMeasure (SpinConfiguration 2)) (B C : ℝ) (N : ℕ) : Prop where
  positive : 0 < C
  window : ∀ {F : Frame}, F.ν = ν → 0 < F.ρ → 4*F.ρ ≤ 1 → 1 ≤ F.ρ*exp F.t →
    N ≤ ⌈4*F.ρ*exp F.t⌉₊ → ∀ {g : Point 2 → ℝ}, PositiveSource g B →
    ∀ {x : Point 2}, ‖x‖ ≤ F.ρ → ∀ {z : Site} {D : Finset Site}, F.Covers (x+F.position z) D →
      Price.Exponential D (F.site g) (F.ρ^3 • F.point (x+F.position z)) (expense (4*F.ρ)) C

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

theorem value (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ N : ℕ, Value ν B C N := by
  obtain ⟨K,hK,hk⟩ := unit_cost hν
  have hP := pointCost_pos
  obtain ⟨C,hC,hc⟩ := Price.local_bound hν (show 0 ≤ (B + 2*pointCost)*K by positivity)
  obtain ⟨N,hn⟩ := eventually_atTop.mp hc
  refine ⟨2*C,N,by positivity,?_⟩
  intro F hF hρ hv hl hN g hg x hx z D hd
  let v := 4*F.ρ
  let s := radius F
  have hv' : v ∈ Ioc (0:ℝ) 1 := ⟨mul_pos (by norm_num) hρ,hv⟩
  have hl' : 1 ≤ v*exp F.t := by unfold v; linarith only [hl]
  have hs : 0 < s := Nat.ceil_pos.mpr (zero_lt_one.trans_le hl')
  have hu := Report.unit_pos hν hs
  have ht : F.cellUnit * Report.unit ν s ≤ K * expense v := by
    rw [Frame.cellUnit,hF]
    exact hk _ _ hv' hl'
  have hr := expense_mem hv'
  have hp := hr.1
  have h₁ (y : Site) : F.site g y * Report.unit ν s ≤ B*K := by
    refine (mul_le_mul_of_nonneg_right (hg.site_le hρ y) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_of_le_one_right hK.le hr.2)) hB
  rw [← hd.probe hρ]
  refine (hn s hN).exponential z D hr (Frame.site_nonneg hρ hg.nonneg)
    (Frame.pointSite_nonneg hρ _) (fun y _ => ?_)
    ((covers hl hx z).pointSite_zero hρ) (fun y _ => ?_)
  · rw [le_div_iff₀ hu]
    linarith only [h₁ y,mul_nonneg hP.le hK.le]
  have he : F.pointSite (x+F.position z) y * Report.unit ν s ≤ pointCost * (K*expense v) := by
    refine (mul_le_mul_of_nonneg_right (Frame.pointSite_le hρ _ _) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hP.le
  have h₂ : 2 / expense v * (F.pointSite (x+F.position z) y * Report.unit ν s) ≤
      2*pointCost*K := by
    refine (mul_le_mul_of_nonneg_left he (div_pos two_pos hp).le).trans_eq ?_
    field_simp
  rw [le_div_iff₀ hu,add_mul,mul_assoc (2 / expense v)]
  linarith only [h₁ y,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end
