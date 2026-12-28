module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts

/-! # The two orientations of the tensor collision on a common annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Multiple.Expansion.Window.Table (ringRegion ring_compact ringRegion_neg)
open Grading (Action)
open Tier.Ward (Velocity)
open Stress.Collision
open Tower.Charge (Isolates Adjoins charge Empty)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ κ : Fin 3 × Fin 3 → ι} {b : ι} {ρ : E → ι} {F : Fin 3 → Fin 3 → E}
    {r t : ℝ} {g : RealTest} {u : Point 2}

def oriented (H : PointSource.Collection ι) (τ κ : Fin 3 × Fin 3 → ι)
    (b : ι) (t : ℝ) : Diagram :=
  fun i j k l u => |t| ^ 3 / 2 * H 3 ![τ (i,j),κ (k,l),b] ![t • u,0,axis 2]

theorem ring_radius (t : ℝ) (u : Point 2) : radius (t • u) = |t| * radius u := by
  rcases le_total 0 t with h|h
  · rw [Geometry.radius_smul h, abs_of_nonneg h]
  rw [← Geometry.radius_neg, ← neg_smul, Geometry.radius_smul (neg_nonneg.mpr h),
    abs_of_nonpos h]

theorem ring_distinct (ht : t ≠ 0) (ht' : |t| ≤ 1) (hu : u ∈ ringRegion) :
    Function.Injective (![t • u,0,axis 2] : Config 2 3) := by
  have hp : 0 < radius (t • u) := by
    rw [ring_radius]
    exact mul_pos (abs_pos.mpr ht) (lt_trans (by norm_num) hu.1)
  have hh : radius (t • u) < 1 := by
    rw [ring_radius]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht').trans_lt
      (hu.2.trans (by norm_num))
  have h₀ : t • u ≠ 0 := by
    intro e
    rw [e] at hp
    simp [radius] at hp
  have h₁ : t • u ≠ axis 2 := by
    intro e
    rw [e, WardFlux.Chart.radius_axis] at hh
    exact lt_irrefl _ hh
  change Function.Injective (Fin.cons (t • u) (![0,axis 2] : Config 2 2))
  refine Fin.cons_injective_iff.mpr ⟨?_,Matrix.injective_pair_iff_ne.mpr (WardFlux.Chart.axis_ne 2).symm⟩
  rintro ⟨i,hi⟩
  fin_cases i
  · exact h₀ hi.symm
  · exact h₁ hi.symm

theorem oriented_testable (hj : PointSource.Joint ν Y H) (ht : t ≠ 0) (ht' : |t| ≤ 1) :
    Testable (oriented H τ κ b t) := by
  intro i j k l α hα hs
  refine Response.integrable_weight hα (ring_compact hs) fun u hu => ?_
  have hc : Continuous (fun x : Point 2 => (![t • x,0,axis 2] : Config 2 3)) := by
    apply continuous_pi
    intro a
    fin_cases a
    · exact show Continuous (fun x : Point 2 => t • x) by fun_prop
    · exact continuous_const
    · exact continuous_const
  exact continuousAt_const.mul ((hj.analytic ![τ (i,j),κ (k,l),b]
    (ring_distinct ht ht' (hs hu))).continuousAt.comp (x := u) hc.continuousAt)

theorem oriented_direct (hr : 0 < r) :
    oriented H τ (fun c => ρ (F c.1 c.2)) b r = direct H τ ρ F b r := by
  funext i j k l u
  simp only [oriented,abs_of_pos hr,direct]

theorem oriented_reverse (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (hr : 0 < r) (hr' : r ≤ 1) (hu : u ∈ ringRegion) (i j k l : Fin 3) :
    oriented H (fun c => ρ (F c.1 c.2)) τ b (-r) i j k l u =
      reverse H τ ρ F b r i j k l u := by
  have hs := ring_distinct (neg_ne_zero.mpr hr.ne')
    (by rw [abs_neg,abs_of_pos hr]; exact hr') hu
  have he := Tower.Charge.Repeat.swap hj hn (ρ (F i j)) (τ (k,l)) ![b]
    (x := (-r) • u) (u := 0) (y := ![axis 2]) hs
  rw [oriented,abs_neg,abs_of_pos hr,reverse,← neg_smul]
  exact congrArg (_ * ·) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
