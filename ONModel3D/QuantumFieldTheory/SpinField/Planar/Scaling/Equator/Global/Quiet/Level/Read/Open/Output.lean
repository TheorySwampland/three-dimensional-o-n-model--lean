module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Open.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Record.Output
import Mathlib.Tactic.Linarith

/-! Fix a matrix output on the near side throughout the comparison.
The upper partner omits the displayed record, while the baseline
contains the original condition. This order allows inner recovery
on the upper partner alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Open

open Finset UniqueCFT.Entropy Success Mix
open Equator.Plane (layer)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification (ampli)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A P Q R : VonNeumannAlgebra H} {d : ℕ} [NeZero d]

abbrev Device (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  unitary (Amplification.Space (Fin d) H →L[ℂ] Amplification.Space (Fin d) H)

variable {u : Device d H} {ι : Type*} [Fintype ι] {Y : ι → H →L[ℂ] H}

def score (u : Device d H) (x : H) (P : VonNeumannAlgebra H) : ℝ :=
  ‖x‖^2 * Strong.output u (direction x) P

theorem output_pair (hu : u.val ∈ ampli (Fin d) A)
    (ha : Factor A) (hq : Apart Q A) (hpr : P ≤ R) (hpq : P ≤ Q) (x : H) :
    score u x Q - score u x R ≤ gain A P Q x := by
  by_cases hx : x = 0
  · simp [hx,score,gain_zero]
  rw [score,score,gain,value,value,← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (Strong.output_gain hu (norm_direction hx) ha hq le_rfl hpr hpq) (sq_nonneg _)

theorem output_record (hu : u.val ∈ ampli (Fin d) A)
    (ha : Factor A) (hpq : P ≤ Q) (hpr : P ≤ R) (hq : Apart Q A) (hr : Apart R A)
    (hy : ∀ i, Y i ∈ R) (hm : ∀ i, Y i ∈ Q.commutant)
    (ht : ∑ i, star (Y i) * Y i = 1) (x : H) :
    score u x Q - score u x R ≤ ∑ i, gain A P Q (Y i x) := by
  by_cases hx : x = 0
  · simp [hx,score,gain_zero]
  have h := mul_le_mul_of_nonneg_left
    (Strong.output_record hu ha hpq hpr hq hr hy hm ht (norm_direction hx)) (sq_nonneg ‖x‖)
  rw [score,score,← mul_sub]
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← gain_smul _ _ _ (norm_pos_iff.mpr hx),← map_smul,
    show (‖x‖ : ℂ) • direction x = x from
      smul_inv_smul₀ (by exact_mod_cast (norm_ne_zero_iff.mpr hx)) _]

namespace Slice

variable {n k : ℕ} {A D R : Finset Sweep.Site} (s : Slice n A D R)

theorem output {u : Device d (Space n k)} (hu : u.val ∈ ampli (Fin d) (part k s.a))
    (x : Space n k) :
    score u x (part k s.r) - score u x (part k s.d) ≤
      value (part k s.front) (part k s.back) x +
      reading s.y (s.er.trans s.r) s.inside x +
      reading s.y (s.mr.trans s.r) (sdiff_subset : layer n \ (s.Y ∪ R) ⊆ layer n) x := by
  have hy (z : Register k s.Y) : port k s.y z ∈ part k s.both :=
    part_mono s.record (port_mem s.y z)
  have hm (z : Register k s.Y) : port k s.y z ∈ (part k s.r).commutant :=
    part_apart s.away (port_mem s.y z)
  have h₁ := (output_record hu (part_factor k s.a)
    (part_mono (ha := s.ur.trans s.r) s.ur) (part_mono s.old) (part_apart s.apr.symm)
    (part_apart s.disjoint.symm) hy hm (port_total k s.y) x).trans (s.measured x)
  have h₂ := output_pair hu (part_factor k s.a) (part_apart (ha := s.both) s.disjoint.symm)
    (part_mono (ha := s.left.trans s.d) (hb := s.d) s.left) (part_mono subset_union_left) x
  have h₃ := s.open_cost x
  simp only [info,localPart_eq k s.a,localPart_eq k s.both,localPart_eq k (s.left.trans s.d),
    localPart_eq k s.front,localPart_eq k s.back] at h₃
  rw [gain] at h₂
  linarith only [h₁,h₂,h₃]

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Open
end
