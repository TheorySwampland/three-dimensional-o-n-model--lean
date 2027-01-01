module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The smaller room keeps the sensor inside both scalar gates.
The gap between the two optical radii pays for differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Transport
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Peak (Sample)
variable {s : Scene hν hS hp} {r : Rates} {δ δ₀ C₀ m ε B C A K U D X : ℝ}
    {n : ℕ} {z : Sample}

structure Width (r : Rates) (δ : ℝ) : Prop where
  first : r.b ∈ Ioc (0:ℝ) (1/4)
  outer : r.b₄ ∈ Ioc 0 r.b
  inner : r.b₂ ∈ Ioc 0 r.b₄
  factor : 20 ≤ r.C
  small : δ ∈ Ioc (0:ℝ) 1

theorem width (hδ : δ ∈ Ioc (0:ℝ) 1) (hd : δ₀ ∈ Ioc (0:ℝ) (δ/10^12))
    (h : s.Room r δ₀ (max 20 C₀)) : Width r δ := by
  have hv : δ₀ ≤ 1/4 := by linarith only [hd.2,hδ.2]
  have hu : δ₀ ≤ 1 := by linarith only [hv]
  exact ⟨⟨h.exponent.1,h.exponent.2.trans hv⟩,
    ⟨h.outer.1,h.outer.2.trans (mul_le_of_le_one_left h.exponent.1.le hu)⟩,
    ⟨h.inner.1,h.inner.2.trans (mul_le_of_le_one_left h.outer.1.le hu)⟩,
    (le_max_left ..).trans h.factor,hδ⟩

def epsilon (r : Rates) (δ : ℝ) := δ*r.b₂/10^6

theorem Width.epsilon (h : Width r δ) : Variation.epsilon r δ ∈ Ioc (0:ℝ) 1 := by
  have hd := h.small.1
  have hi := h.inner.1
  refine ⟨by unfold Variation.epsilon; positivity,?_⟩
  unfold Variation.epsilon
  have he := mul_le_of_le_one_left hi.le h.small.2
  linarith only [he,h.inner.2,h.outer.2,h.first.2]

theorem optical_order (he : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ 103+100*ε ≤ (↑(n+1 : ℕ) : ℝ)*ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((103+100*ε)/ε)
  refine ⟨n+1,by omega,?_⟩
  have hh := (div_lt_iff₀ he).mp hn
  push_cast
  linarith only [he,hh]

theorem absorb (hm : 0 ≤ m) (hn : 103+100*ε ≤ (↑(n+1 : ℕ) : ℝ)*ε) :
    exp m ^ 103 * exp (ε*m)^100 ≤ exp (ε*m)^(n+1) := by
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_natCast_mul,← exp_add,exp_le_exp]
  have hh := mul_le_mul_of_nonneg_right hn hm
  push_cast at hh ⊢
  linarith only [hh]

theorem Width.growth (h : Width r δ) (hm : 0 ≤ m) :
    exp (Variation.epsilon r δ*m)^100 ≤ exp (8*δ*r.b₂*m) := by
  rw [← exp_natCast_mul,exp_le_exp]
  unfold Variation.epsilon
  have hp := mul_nonneg (mul_nonneg h.small.1.le h.inner.1.le) hm
  push_cast
  linarith only [hp]

theorem reserve (hd : 2 ≤ D) : 2*D ≤ D^100 := by
  have hp : 1 ≤ D := by linarith only [hd]
  exact (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hp)).trans
    ((sq D).symm.le.trans (pow_le_pow_right₀ hp (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
