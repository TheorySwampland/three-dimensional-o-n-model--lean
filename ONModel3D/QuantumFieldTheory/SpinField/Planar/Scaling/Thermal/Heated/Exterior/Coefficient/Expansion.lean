module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Word
import Mathlib.Tactic.NormNum

/-! Uniform integrability at fixed thermal order, and the separate
majorant that controls the sum over orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose.Forest (thermal mass exponent gain)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
  {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
  {k M : ℕ} {X : Config 2 (k+k)}

def Estimate (ν : State) (S : LatticeFamily) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (M : ℕ) (X : Config 2 (k+k)) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ A > (0:ℝ), ∀ᶠ i in atTop,
    Forest.Spaced (u i) d (Forest.pinnedSites (u i) (hu i) X) ∧
    ∀ n : ℕ, Forest.Pinned (M+1) (u i) 12 (11/4) A (Forest.pinnedSites (u i) (hu i) X)
      (kernel ν S p M (u i) (hu i) X (n := n))

private theorem small : exponent (11/4) 12 < 3 := by norm_num [exponent]

theorem Estimate.tail (h : Estimate ν S p u hu M X) (n : ℕ) :
    ∀ ε > 0, ∃ L > 0, ∀ᶠ i in atTop,
      mass (M+1) (u i) (fun x : Fin n → LatticeBond =>
        max 0 (|kernel ν S p M (u i) (hu i) X x|-L)) ≤ ε := by
  obtain ⟨d,hd,hd',A,hA,he⟩ := h
  intro ε hε
  obtain ⟨L,hL,hb⟩ := Forest.uniform_tail (M+1) n (k+k) (by norm_num : 0 < 12)
    (by norm_num) small hA hd hd' hε
  exact ⟨L,hL,he.mono fun i hi => hb _ (hu i) _ hi.1 _ (hi.2 n)⟩

def expanded (ν : State) (S : LatticeFamily) (p : RealTest) (M R : ℕ) (hr : 0 < R)
    (X : Config 2 (k+k)) :=
  Dose.Forest.series (M+1) R (Dose.Cumulant.vacuum ν (Unit.T ν) (M+1) R 12) *
    Dose.source ν (Dose.score ν (Unit.T ν) (M+1) R) (insertion ν S p R hr X)

theorem coefficient_eq {R : ℕ} (hr : 0 < R) (n : ℕ) :
    PowerSeries.coeff n (expanded ν S p M R hr X) =
      mass (M+1) R (kernel ν S p M R hr X (n := n)) / n.factorial :=
  Word.coefficient hr (continuous_insertion ν S p R hr X) n

theorem Estimate.control (h : Estimate ν S p u hu M X) {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, Tendsto (fun i =>
      mass (M+1) (u i) (kernel ν S p M (u i) (hu i) X (n := n))) atTop (𝓝 (f n))) :
    Controlled (fun i => expanded ν S p M (u i) (hu i) X) (fun n => f n / n.factorial) := by
  obtain ⟨d,hd,hd',A,hA,he⟩ := h
  obtain ⟨B,hB,hb⟩ := Forest.coefficient_bound (M+1) (k+k) (by norm_num : 0 < 12)
    (by norm_num) small hA hd hd'
  refine ⟨⟨B,hB,gain (11/4) 12,by norm_num [gain],?_⟩,fun n => ?_⟩
  · filter_upwards [he] with i hi n
    rw [coefficient_eq]
    exact hb n _ (hu i) _ hi.1 _ (hi.2 n)
  simp_rw [coefficient_eq]
  exact (hf n).div_const _

theorem controlled (hs : Separated ν S p u hu v hv) (htu : Tendsto u atTop atTop)
    (htv : Tendsto v atTop atTop) (M : ℕ) {k : ℕ} {X : Config 2 (k+k)}
    (hi : Function.Injective X) (hx : ∀ i, ‖X i‖ < 1)
    (ha : Estimate ν S p u hu M X) (hb : Estimate ν S p v hv M X) :
    ∃ a, Controlled (fun i => expanded ν S p M (u i) (hu i) X) a ∧
      Controlled (fun i => expanded ν S p M (v i) (hv i) X) a := by
  choose f hf hg using fun n => same hs htu htv M hi hx n (ha.tail n) (hb.tail n)
  exact ⟨_,ha.control hf,hb.control hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient
end
