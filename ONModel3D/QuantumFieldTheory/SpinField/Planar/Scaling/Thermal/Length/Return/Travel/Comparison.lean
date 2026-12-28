module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Label

/-! Comparison of a finite list of translates along a single
thermal tail. All competing moments at index j are evaluated in the
same free state, which may change at the next mesh index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter QFTInfra.Foundation
open Collision.Split (weight_nonneg weight_sum_le table_repeated shifted)
open FirstZero.Return (Tail)
open List (replicate)
open NonGaussian.Harmonic.Magnetic (mesh)
open StatisticalMechanics.PhaseDiagram.Decay.Duration.Power (windowed_flip)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}

private theorem mesh_compare {ν : State} (hν : Active ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) (k : ℕ) {n : ℕ} (c : Fin n → ℝ) (w : Fin n → Point 2)
    {f F g : RealTest} (hf : Window f) (hF : Window F) (hg : Window g)
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1)
    (hcover : ∀ y, (∑ i, c i * shiftProbe (w i) f y) ≤ F y) :
    ∃ i, repeated (law ν S z a) k (shiftProbe (w i) f) g ≤ repeated (law ν S z a) k F g := by
  let q (i : Fin n) := shiftProbe (w i) f
  have hq (i) : Window (q i) := shifted hf (w i)
  have hw := weight_sum_le z a c q F (fun i => (hq i).1) hF.1 hcover
  obtain ⟨i, hi⟩ := hν.arm_cover
    (weight_nonneg z a hg) (weight_nonneg z a hF)
    (fun i => weight_nonneg z a (hq i)) hc hs hw k
  refine ⟨i, ?_⟩
  rw [table_repeated ν hS z a k (hq i).1 hg.1, table_repeated ν hS z a k hF.1 hg.1,
    windowed_flip, windowed_flip (.replicate k (Collision.Split.weight z a F))]
  exact hi

theorem Snapshot.comparison (h : Snapshot ν S z μ U) : Collision.Split.Comparison μ := by
  intro r f F g hf hF hg hcover k
  obtain ⟨n, c, w, hc, hs, hw, he⟩ := hcover
  have ht (q : RealTest) : Tendsto (fun j => repeated (lawAt ν S z j) k q g)
      (U.val : Filter ℕ) (𝓝 (repeated μ k q g)) :=
    (Complex.continuous_re.tendsto _).comp (h.tendsto (replicate k q) (replicate k g))
  by_contra hn
  have hlt : ∀ᶠ j in (U.val : Filter ℕ), ∀ i : Fin n,
      repeated (lawAt ν S z j) k F g < repeated (lawAt ν S z j) k (shiftProbe (w i) f) g := by
    refine eventually_all.mpr fun i => (ht F).eventually_lt (ht _) (lt_of_not_ge fun hle => ?_)
    exact hn ⟨w i, (hw i).1, (hw i).2, hle⟩
  obtain ⟨j, hj⟩ := hlt.exists
  obtain ⟨i, hi⟩ := mesh_compare (h.free j) h.raw z (mesh j) k c w hf hF hg hc hs he
  exact (hj i).not_ge hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
