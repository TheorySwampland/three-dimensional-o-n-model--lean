module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Region.Info

/-! A contraction outside the record and the observed spin block
dominates each projected diagonal by its original ordered Schmidt
weight. Only the reference state uses a real amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open StatisticalMechanics Strong
open Equator.Loop.Time.Light
open Equator.Prior (Cut)
open Equator.Prior.Volume
open Equator.Plane (data sample block layer block_mono block_sdiff block_disjoint)
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {V : ℝ}

abbrev Space (n k : ℕ) := LatticeSpace (block k (layer n))

def vacuum (n k : ℕ) : Space n k := Wave.full (data (sample n)) (block k (layer n))

def part (k : ℕ) (hA : A ⊆ layer n) : VonNeumannAlgebra (Space n k) :=
  Region (block_mono (le_refl k) hA)

def port (k : ℕ) (hz : Z ⊆ layer n) (z : Register k Z) : Space n k →L[ℂ] Space n k :=
  recordProjection (block_mono (le_refl k) hz) z

theorem part_factor (k : ℕ) (hA : A ⊆ layer n) : Factor (part k hA) := Region.factor _

theorem part_apart {ha : A ⊆ layer n} {hb : B ⊆ layer n} (hd : Disjoint A B) :
    Apart (part k ha) (part k hb) := Region.apart (block_disjoint k hd)

theorem port_mem (hz : Z ⊆ layer n) (z : Register k Z) : port k hz z ∈ part k hz :=
  recordProjection.mem _ _

theorem port_total (k : ℕ) (hz : Z ⊆ layer n) :
    ∑ z, star (port k hz z) * port k hz z = 1 := recordProjection.total _

theorem port_sq (hz : Z ⊆ layer n) (x : Space n k) :
    ∑ z, ‖port k hz z x‖^2 = ‖x‖^2 := by
  have h (z) : port k hz z ∈ (part k hz).commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact port_mem hz z
  exact (Event.project h (port_total k hz) x).norm.symm

theorem port_prob (hz : Z ⊆ layer n) (z : Register k Z) :
    ‖port k hz z (vacuum n k)‖^2 = prob n z :=
  Region.norm_sq_project_full _ _ _

variable {Y : Space n k →L[ℂ] Space n k} {ha : A ⊆ layer n} {hz : Z ⊆ layer n}

theorem port_apply (hy : Y ∈ (part k hz).commutant) (z : Register k Z) (x : Space n k) :
    port k hz z (Y x) = Y (port k hz z x) := by
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hy _ (port_mem hz z)
  rw [← mul_apply_eq_comp,hc,mul_apply_eq_comp]

theorem smaller (hy : ‖Y‖ ≤ 1) (x : Space n k) : ‖Y x‖^2 ≤ ‖x‖^2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((Y.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) hy)) 2

theorem dominated (c : Cut n Z A B T) (hY : ‖Y‖ ≤ 1)
    (hy : Y ∈ (part k hz).commutant) (hA : Y ∈ (part k ha).commutant) :
    Dominated (part k ha) n A B (fun z => port k hz z (Y (vacuum n k))) := by
  intro z
  obtain ⟨S,hS⟩ := Region.spectrum_project (data (sample n)) (block_mono (le_refl k) ha)
    (block_mono (le_refl k) hz) (block_disjoint k c.left.symm) z
  have he (i) : S.weights (port k hz z (vacuum n k)) i =
      prob n z * reference n k A B z i := by
    rw [← port_prob hz]
    have h := hS i
    rw [← block_sdiff,← block_sdiff,region_rest c] at h
    exact h
  refine ⟨S,fun i => ?_⟩
  change S.weights (port k hz z (Y (vacuum n k))) i ≤ _
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hA _ (S.ray i).mem
  rw [← he,port_apply hy,Spectrum.weights,Spectrum.weights,Ray.weight,Ray.weight,
    ← mul_apply_eq_comp,hc,mul_apply_eq_comp]
  exact smaller hY _

theorem measured (c : Cut n Z A B T) (hY : ‖Y‖ ≤ 1)
    (hy : Y ∈ (part k hz).commutant) (hA : Y ∈ (part k ha).commutant) (hV : 0 ≤ V) :
    ∑ z, Event.entropy (part k ha) (port k hz z (Y (vacuum n k))) ≤
      ‖Y (vacuum n k)‖^2 * (9*V + Real.exp (-V)) +
      (16 * Real.exp (-V) + error n k A + 16 * (cube n).expect (above n Z A B T V)) := by
  have h := sum c (part_factor k ha) (dominated c hY hy hA) hV
  simpa only [port_sq] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
