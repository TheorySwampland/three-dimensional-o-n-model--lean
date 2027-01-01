module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose the exponent of the common aperture before the visit rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Peak (Sample)
open Peak.Curvature (atStep scale)
variable {r : Rates} {j : ℕ} {q : Sample}

variable {δ C₀ γ N M' m n a q₀ c k₀ C B : ℝ} {s₀ : Scene hν hS hp} {z : Sample}

def power (E : Scheme ν) := max (1024:ℝ) (1024/E.data.σ)

theorem power_large (E : Scheme ν) : 1024 ≤ power E := le_max_left ..

theorem power_gain (E : Scheme ν) : 1024 ≤ power E*E.data.σ :=
  (div_le_iff₀ E.data.exponent.1).mp (le_max_right ..)

def limit (s₀ : Scene hν hS hp) (E : Scheme ν) :=
  min (min (1/1024:ℝ) s₀.initial.g.margin) (1/(1024*power E))

theorem limit_pos (s₀ : Scene hν hS hp) (E : Scheme ν) : 0 < limit s₀ E := by
  have hh : 0 < power E := by linarith only [power_large E]
  exact lt_min (lt_min (by norm_num) s₀.initial.g.margin_pos) (by positivity)

structure Order (s₀ : Scene hν hS hp) (r : Rates) (E : Scheme ν) : Prop where
  center : 0 < r.b_x
  field : 1024*(power E*r.b_x) ≤ r.b_f
  cost : r.b_f ≤ s₀.initial.g.margin
  small : 1024*r.b_f ≤ 1
  inner : 1024*r.b_f ≤ r.b₂
  width : 1024*r.b_f ≤ r.b

theorem order {E : Scheme ν} (hr : s₀.Room r δ C₀) (hd : δ ≤ limit s₀ E) :
    Order s₀ r E := by
  obtain ⟨⟨hd₀,hd₁⟩,hd₂⟩ := show (δ ≤ 1/1024 ∧ δ ≤ s₀.initial.g.margin) ∧
      δ ≤ 1/(1024*power E) by simpa only [limit,le_min_iff] using hd
  have hi := hr.exponent.2
  have hh := hr.outer.2.trans (mul_le_of_le_one_left hr.exponent.1.le
    (by linarith only [hd₀]))
  have hj := (hr.inner.2.trans (mul_le_of_le_one_left hr.outer.1.le
    (by linarith only [hd₀]))).trans hh
  have he := hr.field.2.trans (mul_le_mul_of_nonneg_right hd₀ hr.inner.1.le)
  have ht := hr.sensor.2.trans (mul_le_of_le_one_left hr.field.1.le
    (by linarith only [hd₀]))
  have hk := hr.annulus.2.trans (mul_le_mul_of_nonneg_right hd₂ hr.sensor.1.le)
  have hp : 0 < power E := by linarith only [power_large E]
  have hf : 1024*power E*r.b_x ≤ r.b_h := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    rw [one_div,mul_comm _ r.b_h] at hk
    rwa [div_eq_mul_inv]
  refine ⟨hr.annulus.1,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hi,hj,he,ht,hf,hd₀,hd₁,hr.field.1]

theorem Order.range {E : Scheme ν} (h : Order s₀ r E) (hm : 0 ≤ M)
    (ht : 100 ≤ r.b_x*M) : Range (r.b_x*M) (power E*(r.b_x*M)) (r.b_f*M) :=
  ⟨ht,mul_le_mul_of_nonneg_right (power_large E) (mul_nonneg h.center.le hm),
    by linarith only [mul_le_mul_of_nonneg_right h.field hm]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
