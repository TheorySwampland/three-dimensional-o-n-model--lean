module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single local bound keeps both the amplitude and the modulus
of the physical source. The same bound will be applied to remote
bands and to the scalar counterterm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

def At (f : Point 2 → ℝ) (y : Point 2) (H : ℝ) : Prop :=
  f y ≤ H ∧ ∀ v : Point 2, dist v y ≤ 1 →
    |f v - f y| ≤ H*dist v y^(1/8:ℝ)

theorem At.mono (hf : At f y H) (he : H ≤ M) : At f y M :=
  ⟨hf.1.trans he,fun _ hv => (hf.2 _ hv).trans
    (mul_le_mul_of_nonneg_right he (rpow_nonneg dist_nonneg _))⟩

theorem At.perturb (hf : At f y H) (hg : At g y M) (hn : 0 ≤ g)
    (ht : t ∈ Icc (0:ℝ) 1) : At (f+t • g) y (H+M) := by
  refine ⟨add_le_add hf.1 ((mul_le_of_le_one_left (hn y) ht.2).trans hg.1),?_⟩
  intro v hv
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_comm,← mul_sub]
  rw [add_mul]
  refine (abs_add_le ..).trans (add_le_add (hf.2 _ hv) ?_)
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hg.2 _ hv)

theorem At.oscillation (h : At f y H) (hH : 0 ≤ H) (hσ : σ ≤ 1/8)
    (b : Point 2) (hb : dist b y ≤ 1) :
    |f b-f y| ≤ H*dist b y^σ := by
  by_cases he : b = y
  · rw [he,sub_self,abs_zero]
    exact mul_nonneg hH (rpow_nonneg dist_nonneg _)
  exact (h.2 _ hb).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hb hσ) hH)

def light (g : Point 2 → ℝ) (y : Point 2) := At g y (‖y‖^(-(17/4:ℝ)))

theorem test_light (hg : Test 1 x g) (hy : 2 ≤ dist y x) : light g y := by
  have hz (v : Point 2) (hv : dist v y ≤ 1) : g v = 0 := by
    by_contra hn
    have he : dist v x < 1 := hg.open_ball hn
    linarith only [hy,hv,he,dist_triangle y v x,dist_comm y v]
  refine ⟨by rw [hz y (by simp)]; positivity,fun v hv => ?_⟩
  rw [hz _ hv,hz y (by simp),sub_self,abs_zero]
  positivity

theorem wide_light (hg : Wide L c x g) (hy : 2*(depth x*L*depth c)^4 ≤ ‖y‖) :
    light g y := ⟨hg.decay _ hy,hg.variation _ hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
