module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Wall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The scaled derivative has a uniform exponential price
in the background source. Its center can be displaced from
the chosen lattice origin by up to one smoothing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Stress.Fixed.Gap

structure Pressure (ν : State) (B : ℝ) (i : Fin 3) (C : ℝ) (N : ℕ) : Prop where
  positive : 0 < C
  window : ∀ {F : Frame}, F.ν = ν → 0 < F.ρ → 4*F.ρ ≤ 1 → 1 ≤ F.ρ*exp F.t →
    N ≤ radius F → ∀ {g : Point 2 → ℝ}, PositiveSource g B →
    ∀ {x : Point 2}, ‖x‖ ≤ F.ρ → ∀ {z : Site} {D : Finset Site},
      F.Covers (x+F.position z) D →
      Price.Exponential D (F.site g) (F.ρ^4 • derivative F (x+F.position z) i)
        (expense (4*F.ρ)) C

theorem pressure (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) (i : Fin 3) :
    ∃ C : ℝ, ∃ N : ℕ, Pressure ν B i C N := by
  obtain ⟨K,hK,hk⟩ := Insertion.unit_cost hν
  have hP := size_pos i
  obtain ⟨C,hC,hc⟩ := Price.local_bound hν (show 0 ≤ (B + 4*size i)*K by positivity)
  obtain ⟨N,hn⟩ := eventually_atTop.mp hc
  refine ⟨2*C+2*C,N,by positivity,?_⟩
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
  have hr := Insertion.expense_mem hv'
  have hp := hr.1
  have h₁ (y : Site) : F.site g y * Report.unit ν s ≤ B*K := by
    refine (mul_le_mul_of_nonneg_right (hg.site_le hρ y) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_of_le_one_right hK.le hr.2)) hB
  rw [← probe_eq hρ hd]
  refine (hn s hN).signed z D hr (Frame.site_nonneg hρ hg.nonneg) (fun y _ => ?_) ?_ (fun y _ => ?_)
  · rw [le_div_iff₀ hu]
    linarith only [h₁ y,mul_nonneg hP.le hK.le]
  · intro y hy
    rw [site,fraction_zero hρ (covers hl hx z) hy,mul_zero,zero_div]
  have he : |site F (x+F.position z) i y| * Report.unit ν s ≤ size i * (K*expense v) := by
    refine (mul_le_mul_of_nonneg_right (site_le hρ _ _ _) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hP.le
  have h₂ : 2 / expense v * (2 * (|site F (x+F.position z) i y| * Report.unit ν s)) ≤
      4*size i*K := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he zero_le_two)
      (div_pos two_pos hp).le).trans_eq ?_
    field_simp
    norm_num
  rw [le_div_iff₀ hu,add_mul,mul_assoc (2 / expense v),mul_assoc (2:ℝ)]
  linarith only [h₁ y,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end
