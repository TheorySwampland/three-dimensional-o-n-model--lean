module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Mesh
import Mathlib.Tactic.Ring

/-! Logarithmic time at the peak is the logarithm of four times
the prediction radius. At a primary limit the fixed shift back to
the window scale preserves the limit law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter MeasureTheory QuantumFieldTheory.SpinField Critical NonGaussian Planar.Scaling
open Selection.Speed (spacing spacing_neg_log)
open Equator.Rigid.Special (primaryLaws primary_shift)
open Projection (mesh rebase)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {N i k : ℕ → ℕ}

local notation "Y" => law ν S (probeUnit ν S f) ∘ spacing

def tick (j : ℕ) := Real.log 2 * j

theorem tick_late : Tendsto tick atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (Real.log_pos one_lt_two)

theorem log_spacing {n : ℕ} (hn : 0 < n) :
    spacing (Real.log (n : ℝ)) = reciprocal n hn := by
  simpa only [reciprocal,Real.log_inv,neg_neg] using spacing_neg_log (reciprocal n hn)

theorem log_late (h : Tendsto N atTop atTop) :
    Tendsto (fun i => Real.log (N i : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

theorem mesh_law_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (f : RealTest) (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (i k : ℕ) :
    mesh_law ν S f N hN i k = (law ν S (probeUnit ν S f) ∘ spacing)
      (Real.log (mesh N (fun _ => 0) i : ℝ) + tick k) := by
  have hn : 0 < (N i : ℝ) := Nat.cast_pos.mpr (hN i)
  rw [mesh_law,← log_spacing,Function.comp_apply]
  have he : Real.log ((4 * 2^k * N i : ℕ) : ℝ) =
      Real.log (mesh N (fun _ => 0) i : ℝ) + tick k := by
    simp only [mesh,tick,pow_zero,mul_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
      Real.log_mul (by positivity : (4:ℝ)*2^k ≠ 0) hn.ne',
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity : (2:ℝ)^k ≠ 0),
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hn.ne',Real.log_pow]
    ring
  rw [he]

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop)

include hν hS hf hLate

theorem mesh_horizon (hQ : Tendsto (fun r => mesh_law ν S f N hN r 0) atTop (𝓝 Q)) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧
      Approaches (mesh_law ν S f N hN) J (primaryLaws ν S f) := by
  have ht := log_late (Projection.mesh_late hLate (fun _ => 0))
  have hl : Tendsto (fun r => Y (Real.log (mesh N (fun _ => 0) r : ℝ))) atTop (𝓝 Q) := by
    refine hQ.congr fun r => ?_
    rw [mesh_law_eq,tick,Nat.cast_zero,mul_zero,add_zero]
  obtain ⟨J,hJ,_,ha⟩ := horizon hν hS hf ht hl (tendsto_neg_atTop_atBot.comp tick_late) tick_late
  refine ⟨J,hJ,?_⟩
  rw [show mesh_law ν S f N hN = (fun i k => Y (Real.log (mesh N (fun _ => 0) i : ℝ) + tick k))
    from funext fun i => funext fun k => mesh_law_eq ν S f N hN i k]
  exact ha

theorem primary_rebase (hi : Tendsto i atTop atTop) (hQ : Q ∈ primaryLaws ν S f)
    (h : Tendsto (fun r => mesh_law ν S f N hN (i r) (k r)) atTop (𝓝 Q)) :
    Tendsto (fun r => law ν S (probeUnit ν S f) (reciprocal (rebase (N ∘ i) k r)
      (Nat.mul_pos (pow_pos (by decide) _) (hN (i r))))) atTop (𝓝 Q) := by
  have ht := log_late (Projection.mesh_late (hLate.comp hi) k)
  have hl : Tendsto (fun r => Y (Real.log (mesh (N ∘ i) k r : ℝ))) atTop (𝓝 Q) := by
    refine h.congr fun r => ?_
    have hp : 0 < mesh (N ∘ i) k r := Nat.mul_pos (by positivity) (hN (i r))
    rw [Function.comp_apply,log_spacing hp]
    rfl
  refine (primary_shift hν hS hf _ ht Q hQ hl _ _ (tendsto_const_nhds (x := -Real.log 4))).congr
    fun r => ?_
  have hp : 0 < (rebase (N ∘ i) k r : ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos (by positivity) (hN (i r)))
  have he : mesh (N ∘ i) k r = 4 * rebase (N ∘ i) k r := mul_assoc ..
  have hn : 0 < rebase (N ∘ i) k r := Nat.cast_pos.mp hp
  rw [Function.comp_apply,he,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hp.ne',add_comm,neg_add_cancel_left,log_spacing hn]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
end
