module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Ungated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At angular order zero only the radial and first-order weights
remain. A single physical cutoff preserves both classes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

open Final.Raw (gateAt)
variable {I : Site → ℝ}

def restrict (F : Frame) (R : ℝ) (I : Site → ℝ) (z : Site) :=
  cut (R⁻¹/4) (F.position z) * I z

theorem supported (hr : 0 < R) (I : Site → ℝ) (z : Site)
    (hz : restrict F R I z ≠ 0) : ‖F.position z‖ ≤ R⁻¹ := by
  by_contra! hn
  have hi : 4*(R⁻¹/4) ≤ ‖F.position z‖ := by linarith only [hn]
  exact hz (by rw [restrict,cut_zero (by positivity) hi,zero_mul])

theorem suitable (hi : Suitable F B q I) :
    Suitable F B q (restrict F R I) := by
  have hb (z : Site) : |restrict F R I z| ≤ |I z| := by
    have hh := cut_mem (R⁻¹/4) (F.position z)
    rw [restrict,abs_mul,abs_of_nonneg hh.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hh.2
  rcases hi with hi|hi
  · refine Or.inl ⟨fun z => (hb z).trans (hi.bound z),?_⟩
    intro z y hz hy he
    rw [restrict,restrict,hi.radial _ _ hz hy he,cut,cut,he]
  exact Or.inr (fun z => (hb z).trans (hi z))

def Split (C : ℝ) :=
  ∀ {K t s u ε : ℝ} {x : Point 2}, Bench K t s u x → 0 < ε →
    ∀ F : Frame, ∃ I J : Site → ℝ,
      Weight F (Gate.scale t s u x) (Gate.origin s u x) I ∧
      Minor F (Gate.scale t s u x) (Gate.origin s u x) J ∧
      ∀ z, gateAt F t s u ε x z = C*(I z+J z)

theorem split_exists : ∃ C ≥ (1:ℝ), Split C := by
  obtain ⟨C,hC,h⟩ := Gate.result
  refine ⟨C,hC,?_⟩
  intro K t s u ε x e hε F
  obtain ⟨A,ha⟩ := side e.high
  have hv := ha.small e.high
  have hx : A ≤ ‖x+A • (0:Point 2)‖/100 := by
    rw [smul_zero,add_zero]
    linarith only [ha.positive,hv,e.location.1]
  have hy : √s*u*A ≤ 1 := by
    have hp := e.positive
    have hh := (mul_le_of_le_one_right (sqrt_nonneg _) e.motion.2).trans
      (sqrt_bounds e.high e.curve).2
    exact (mul_le_mul_of_nonneg_right hh ha.positive.le).trans
      ((le_inv_mul_iff₀ hp).mp (by rw [mul_one]; linarith only [ha.positive,hv]))
  obtain ⟨I,J,hI,hJ,hg⟩ := h F ha.positive e.curvature hε e.motion.1 hx hy 0
    (by decide) 0 (by simp)
  simp only [smul_zero,add_zero,iteratedFDeriv_zero_apply] at hI hJ hg
  exact ⟨I,J,hI,hJ,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
