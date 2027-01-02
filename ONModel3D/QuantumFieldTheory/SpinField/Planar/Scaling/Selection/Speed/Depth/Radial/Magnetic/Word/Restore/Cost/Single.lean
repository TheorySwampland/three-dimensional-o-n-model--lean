module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Levels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Spot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The smaller levels at one insertion are paid by the logarithm of its own ratio of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical

variable {I : Type} {z : I → Point 2} {R : I → ℝ}
    {T : Finset (ℕ × Site)} {j : ℕ} {a c u D : ℝ}

open Product (Spot)

theorem empty_end (x : Point 2) (ha : 0 < a) :
    omega (fun _ : Unit => x) (fun _ => a) (a/2) = 0 := by
  unfold omega
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  have hh := Network.Volume.balls_eq_empty (fun _ : Unit => x) (fun _ => a)
    (u := u) fun _ => hu.2.trans_lt (half_lt_self ha)
  simp only [density,mass,hh,measureReal_empty,zero_div]

theorem single (p : Spot) {t : ℝ} (ht : 4 ≤ t) (n : ℕ) (hc : 1 ≤ c) :
    omega (fun _ : Unit => p.x) (fun _ => p.size t n) (2*(c*p.R)) ≤
      8*unitVolume * (Real.log (4*c) + n*Real.log t) := by
  have hp := p.start
  have hs := p.size_pos ht n
  have ht₀ : 1 ≤ t := by linarith only [ht]
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hx : p.size t n ≤ p.R :=
    div_le_self hp.le (one_le_pow₀ ht₀)
  have hle : p.size t n / 2 ≤ 2*(c*p.R) := by
    linarith only [hp,hx,mul_le_mul_of_nonneg_right hc hp.le]
  have h := Network.Flow.omega_beyond (z := fun _ : Unit => p.x)
    (s := fun _ => p.size t n) (fun _ => hs)
    (fun _ _ => by simpa [radius] using (half_pos hs).le) (half_pos hs) hle
  have ht' : 0 < t := zero_lt_one.trans_le ht₀
  have he : 2*(c*p.R) / (p.size t n / 2) = 4*c * t^n := by
    rw [Product.Spot.size]
    field_simp
    ring
  rwa [empty_end p.x hs,zero_add,he,Real.log_mul (by positivity) (by positivity),Real.log_pow] at h

variable {b : ℕ → ℝ}

theorem small (p : Spot) {t : ℝ} (ht : 4 ≤ t) (n : ℕ)
    (hb : ∀ j, 0 < b j) (hr : ∀ j, 2*b j ≤ b (j+1)) (hc : 1 ≤ c)
    (hn : ∀ w ∈ T, p.size t n ≤ c*b w.1 ∧
      2*dist (axis (b w.1) w.2) p.x + b w.1 ≤ c*b w.1)
    (hD : ∀ w ∈ T, b w.1 ≤ p.R) :
    T.card * credit c ≤ 8*unitVolume * (Real.log (4*c) + n*Real.log t) := by
  exact (count hb hr (zero_lt_one.trans_le hc) (z := fun _ : Unit => p.x)
    (R := fun _ => p.size t n) (fun _ => p.size_pos ht n)
    (fun w hw => ⟨(),hn w hw⟩) hD).trans (single p ht n hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end
