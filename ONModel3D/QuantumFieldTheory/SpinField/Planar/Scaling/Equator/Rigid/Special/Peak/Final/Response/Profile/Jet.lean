module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Optic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The profile jet is tested only on the closed ball associated to the
gate. This accommodates both a spatially local length and the full profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}


def Jet (w : Window) (q : E → Point 2 → ℝ) (r : E) (m : ℕ) (D : ℝ) :=
  ∀ j, 0 < j → j ≤ m → ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
    Local w (fun _ => 1) D (fun y => iteratedFDeriv ℝ j (fun t => q t y) r v)

theorem jet_of_bound (hD : 0 ≤ D)
    (hb : ∀ j, 0 < j → j ≤ m → ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      let d := fun y => iteratedFDeriv ℝ j (fun t => q t y) r v
      (∀ y, ‖y‖ ≤ 4*w.f → |d y| ≤ D) ∧ ∀ y z, ‖y‖ ≤ 4*w.f → ‖z‖ ≤ 4*w.f →
        dist z y ≤ 1 → |d z - d y| ≤ D*dist z y) : Jet w q r m D := by
  intro j hj hm v hv
  obtain ⟨h₁,h₂⟩ := hb j hj hm v hv
  refine ⟨hD,fun y hy => ?_,fun y z hy hz hd => ?_⟩
  · simpa only [mul_one] using h₁ y hy
  rw [mul_one]
  exact (h₂ y z hy hz hd).trans (mul_le_mul_of_nonneg_left (Chart.unit_slope hd) hD)

theorem local_add (hf : Local w (fun _ => 1) D f) (hg : Local w (fun _ => 1) K g) :
    Local w (fun _ => 1) (D+K) (fun y => f y+g y) := by
  refine ⟨add_nonneg hf.positive hg.positive,fun y hy => ?_,fun y z hy hz hd => ?_⟩
  · rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (hf.value y hy) (hg.value y hy))
  rw [add_sub_add_comm,add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf.change y z hy hz hd) (hg.change y z hy hz hd))

theorem test_mul {B : ℝ} (hg : Test B x g) (hB : 1 ≤ B) (ha : |a| ≤ 1) (w : Window) :
    Local w (fun _ => 1) 1 (fun y => a * g y) := by
  refine ⟨zero_le_one,fun y _ => ?_,fun y z _ _ _ => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul ha (hg.bounded y) (abs_nonneg _) zero_le_one
  rw [← mul_sub,abs_mul,mul_one,one_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans
    ((hg.smooth z y).trans (rpow_le_rpow (div_nonneg dist_nonneg (zero_le_one.trans hB))
      (div_le_self dist_nonneg hB) (by norm_num)))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
