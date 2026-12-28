module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Residence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Annulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sparse-set time moment, uniform over finite free graphs,
with the second charge at the actual dyadic scale. The ordinary
endpoint factor is kept separate from all powers of the clock. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint betaChi)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.NearLeg (exists_scale)
open NonGaussian.Encounter (cube)
open NonGaussian.Relative (clock duration)
open Collision.Fusion (A)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ} {ρ θ : ℝ}

theorem dyadic (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hm : Odd m) (hg : 3 < (3-(ρ+3*θ))*(m:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i R : ℕ} {Λ S : Finset Site} {o : Site}
      (a b : ↥Λ) (f : Site → ↥Λ), (∀ z ∈ S, (f z).val = z) → S ⊆ cube o (3*2^i) →
      8 * (2:ℝ)^i ≤ R → (R:ℝ) ≤ 4 * dist a.val b.val →
      (∀ z ∈ S, (2:ℝ)^i ≤ 8 * dist a.val z ∧ (R:ℝ) ≤ 4 * dist b.val z) →
      (clock f).power (NonGaussian.Bridge.Occupation.law (freeGraph betaChi_pos.le Λ) a b) S m ≤
        C * A ν R * (((S.card:ℝ)/((2:ℝ)^i)^3)^θ * duration ν ρ i)^m := by
  rw [free_unique hν free_at_chi]
  let β : Thermal.Length.Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  obtain ⟨L,K,s⟩ := exists_scale hg
  obtain ⟨Q,C,hQ,hC,h⟩ := Thermal.Length.Marked.Visit.charge hρ hr m
  have hK := s.pos
  have hL := s.two
  refine ⟨K * (L:ℝ)^((3-(ρ+3*θ))*m) * Q * C,by positivity,?_⟩
  intro i R Λ S o a b f hf hs hi hab hz
  have hR : 0 < R := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hi)
  obtain ⟨h₁,he,hd⟩ := h β hR hi hab hz
  have hp := (mul_pos hC (Collision.Fusion.Estimate.A_pos free_at_chi hR)).le
  refine (residence free_at_chi s ht ht' hm (by positivity) hs a b hf hp h₁ he hd).trans_eq ?_
  simp only [duration,Nat.cast_pow,Nat.cast_two]
  rw [mul_assoc _ C]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
