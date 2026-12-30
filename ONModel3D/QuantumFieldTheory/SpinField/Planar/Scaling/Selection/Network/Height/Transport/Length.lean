module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Take the intermediate wall radius to be a reciprocal integer.
Every sufficiently late reading can then be taken on exactly the
integer grid used for the thermal test. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (Measured)
open Eliminate (sampleMesh sampleMesh_val)
open Eliminate.Origin (Middle)
open Eliminate.Origin.Cap.Traction (travels beyond_of_travels)
open Thermal.Exclusion.Detection.Mixing (factor)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R : Spacing}

theorem length (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (k : ℕ) :
    ∃ (n : ℕ) (hn : 0 < n), (reciprocal n hn).val < 1/4096 ∧
      factor k * (reciprocal n hn).val ≤ 2 ∧
      ∃ C ≥ (0:ℝ), Middle ν S p Q (reciprocal n hn) C := by
  obtain ⟨L,hL,M,hM,hT⟩ := travels hν hS hp hw Q hQ
  obtain ⟨C,hC,hb⟩ := beyond_of_travels hν hS hL hM
  obtain ⟨ρ,hρ,ht⟩ := (hb.and hT).exists
  obtain ⟨D,hD⟩ := exists_nat_gt (max (max 1 (ρ/256)) (factor k))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (max_lt_iff.mp hD).1
  have hd : ρ < 256*(D:ℝ) := by rwa [div_lt_iff₀ (by norm_num),mul_comm] at h₂
  have hpos := zero_lt_one.trans h₁
  have hn : 0 < 100000*D := Nat.mul_pos (by decide) (Nat.cast_pos.mp hpos)
  let R := reciprocal (100000*D) hn
  have he : (D:ℝ)*R.val = 1/100000 := by
    simp only [R,reciprocal,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have hR : R.val < 1/4096 := by
    have : R.val ≤ (D:ℝ)*R.val := le_mul_of_one_le_left R.property.le h₁.le
    linarith only [this,he]
  have hf : factor k * R.val ≤ 2 := by
    exact (mul_le_mul_of_nonneg_right (max_lt_iff.mp hD).2.le R.property.le).trans
      (he.trans_le (by norm_num))
  have hm := Eliminate.Origin.Signal.middle hν hS hp (D := D)
    (by exact_mod_cast h₁.le) hd (by rw [mul_assoc (64:ℝ),he]; norm_num) hC (hρ hp hw hQ (ht R))
  exact ⟨_,hn,hR,hf,2*C,mul_nonneg zero_le_two hC,hm⟩

variable {n : ℕ} (hn : 0 < n) {r : ℕ → ℕ} (hr : StrictMono r) (h₀ : ∀ i, 0 < r i)

include h₀ in
theorem sample_exact (i : ℕ) :
    sampleMesh (reciprocal n hn) (r i) = reciprocal (n*r i) (Nat.mul_pos hn (h₀ i)) := by
  apply Subtype.ext
  rw [sampleMesh_val _ (h₀ i)]
  simp [reciprocal,div_eq_mul_inv,mul_comm]

include hr h₀ in
theorem sample_realizes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh (reciprocal n hn) (r i)))
      atTop (𝓝 Q)) : Uniqueness.Realizes ν S p (fun i => n*r i) Q := by
  have hs : StrictMono (fun i => n*r i) := fun _ _ h => Nat.mul_lt_mul_of_pos_left (hr h) hn
  have hpos := fun i => Nat.mul_pos hn (h₀ i)
  exact ⟨hs,hpos,probe_limit_of_tendsto hν hS hp (vanishing_reciprocal hs hpos)
    (hl.congr fun i => congrArg (law ν S (probeUnit ν S p)) (sample_exact hn h₀ i))⟩

include hr h₀ in
theorem sample_scale :
    Tendsto (fun i => (r i : ℝ) / (↑(n*r i) : ℝ)) atTop (𝓝 (reciprocal n hn).val) := by
  refine ((Eliminate.radius_limit (reciprocal n hn)).comp hr.tendsto_atTop).congr fun i => ?_
  change (sampleMesh (reciprocal n hn) (r i)).val * (r i : ℝ) = _
  rw [sample_exact hn h₀,div_eq_inv_mul]
  rfl

include h₀ in
theorem sample_time (i : ℕ) :
    (sampleMesh (reciprocal n hn) (r i)).val = (Real.exp (Real.log (n*r i : ℕ)))⁻¹ := by
  rw [sample_exact hn h₀,Real.exp_log (Nat.cast_pos.mpr (Nat.mul_pos hn (h₀ i)))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
