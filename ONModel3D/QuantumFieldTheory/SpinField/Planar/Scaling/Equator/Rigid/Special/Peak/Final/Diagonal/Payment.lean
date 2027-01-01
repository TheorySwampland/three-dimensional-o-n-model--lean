module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of replacing the two marks depends on
the chosen cutoff exponents but is independent of time,
curvature and the observed sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r₀ v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
variable {d : Point 2} {B G : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ C₀ L M T : ℝ}
open Peak (Sample)
open Peak.Exchange (band band_mono)

variable {q : ℝ}

def constant (B τ δ : ℝ) := exp (3:ℝ)*(1+(∫ y, weight τ δ y)*fee B)

theorem constant_ge (hb : 1 ≤ B) (τ δ : ℝ) : 1 ≤ constant B τ δ := by
  have hp := zero_le_one.trans hb
  refine one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) ?_
  exact le_add_of_nonneg_right (mul_nonneg (integral_nonneg fun y => (positive τ δ y).le)
    (by unfold fee; positivity))

theorem payment (p : Comparison F w t s n v τ δ ε (exp (-(q/2))) B
      (exp (L*v)) (exp (T*v)) (exp (L*(4*n))))
    (b : Budget L T J n q v δ) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hw : 0 < w.f)
    (hu : w.u^(-τ) ≤ exp (n/100)) (hq : 2 ≤ q)
    (ha : Contact F w t s (exp (-(q/2))) (exp (J*v) * exp (-(q/2))^(1/2:ℝ))) :
    |residual F w n (exp (-q)) t s| ≤ constant B τ δ * exp (-(2*v)) := by
  have ht := p.range.time.2
  have he : exp t*exp (-q) ≤ exp (-(q/2)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [ht,hq]
  have hb := p.constant.price.1
  have hi : 0 ≤ ∫ y, weight τ δ y := integral_nonneg fun y => (positive τ δ y).le
  refine (p.bound hν hρ hA hw (exp_pos _) he ha).trans ?_
  refine le_trans (mul_le_mul (exp_le_exp.mpr (by linarith only [ht] : 3*t ≤ 3))
    (add_le_add b.mass_bound (mul_le_mul_of_nonneg_left (b.total hb hu) hi))
    (add_nonneg (by positivity) (mul_nonneg hi p.nonnegative)) (exp_pos _).le) ?_
  unfold constant
  exact le_of_eq (by ring)

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
