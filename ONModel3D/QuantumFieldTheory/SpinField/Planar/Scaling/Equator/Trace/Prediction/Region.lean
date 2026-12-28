module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Trim
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform mass of the retained observation region

On a physical cube of radius M, the number of cells is paid by
their volumes. Both allowed velocities have weight bounded by 1 + 2M. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress (position)
open Stress.Fixed Construction ContactGrid
open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics (shift)

namespace Magnetic

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {p : RealTest}
    {w : Word} {b : Spacing}

variable {M : ℕ} {x : Site} {T : Stencil}

def cut (b : Spacing) (M : ℕ) := ⌊(M:ℝ) / b.val⌋₊

def inside (T : Stencil) (b : Spacing) (M : ℕ) :=
  T.sites.filter fun x => x ∈ box (cut b M)

def factor (w : Word) (b : Spacing) (x : Site) := w.move.weight (latticePoint b.val x)

theorem cut_le (b : Spacing) (M : ℕ) : b.val * cut b M ≤ (M:ℝ) :=
  (le_div_iff₀' b.property).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) b.property.le))

theorem factor_le (w : Word) (hx : x ∈ box (cut b M)) :
    |factor w b x| ≤ 1 + 2*(M:ℝ) := by
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)
  have h' : |(x 0:ℝ)| ≤ (cut b M:ℝ) :=
    abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have he := (mul_le_mul_of_nonneg_left h' b.property.le).trans (cut_le b M)
  unfold factor
  cases w.move with
  | dilation => simp [Motion.weight]
  | special =>
    change |2 * (b.val * (x 0 : ℝ))| ≤ _
    rw [abs_mul,abs_mul,abs_of_pos b.property,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [he]

theorem volume (T : Stencil) (M : ℕ) (hb : b.val ≤ 1) :
    ((inside T b M).card:ℝ) * b.val^3 ≤ (2*(M:ℝ)+1)^3 := by
  have h : inside T b M ⊆ box (cut b M) := fun _ hx => (Finset.mem_filter.mp hx).2
  have hc : ((inside T b M).card:ℝ) ≤ (2*(cut b M:ℝ)+1)^3 := by
    have he := Finset.card_le_card h
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card] at he
    exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg b.property.le 3)).trans ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) b.property.le)
    (by linarith only [cut_le b M,hb]) 3

def mass (M : ℕ) := (1+2*(M:ℝ)) * (2*(M:ℝ)+1)^3

theorem mass_pos (M : ℕ) : 0 < mass M := by unfold mass; positivity

theorem weight_bound (T : Stencil) (M : ℕ) (w : Word) (hb : b.val ≤ 1) :
    ∑ x ∈ inside T b M, |factor w b x| * b.val^3 ≤ mass M := by
  calc
    _ ≤ ∑ _x ∈ inside T b M, (1+2*(M:ℝ)) * b.val^3 :=
      Finset.sum_le_sum fun _ hx =>
        mul_le_mul_of_nonneg_right (factor_le w (Finset.mem_filter.mp hx).2)
          (pow_nonneg b.property.le _)
    _ = (1+2*(M:ℝ)) * (((inside T b M).card:ℝ) * b.val^3) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ mass M := mul_le_mul_of_nonneg_left (volume T M hb) (by positivity)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
