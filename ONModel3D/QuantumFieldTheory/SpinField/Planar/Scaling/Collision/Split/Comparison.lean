module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Comparison.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Label

/-! Comparison with a finite average of translated magnetic windows.
The lattice winner can depend on the spacing. Finiteness of the original
list gives a winning translate for the continuum moments as well. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Duration.Power (windowed_flip)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem shifted {f : RealTest} (hf : Window f) (u : Point 2) :
    Window (shiftProbe u f) :=
  ⟨hf.1.comp_homeomorph (Homeomorph.subRight u), fun y => hf.2 (y - u)⟩

private theorem mesh_compare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) (k : ℕ) {n : ℕ} (c : Fin n → ℝ) (w : Fin n → Point 2)
    {f F g : RealTest} (hf : Window f) (hF : Window F) (hg : Window g)
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1)
    (hcover : ∀ y, (∑ i, c i * shiftProbe (w i) f y) ≤ F y) :
    ∃ i, repeated (law ν S z a) k (shiftProbe (w i) f) g ≤ repeated (law ν S z a) k F g := by
  let q (i : Fin n) := shiftProbe (w i) f
  have hq (i) : Window (q i) := shifted hf (w i)
  have hw := weight_sum_le z a c q F (fun i => (hq i).1) hF.1 hcover
  obtain ⟨i, hi⟩ := arm_cover (Threshold.state_of_free hν) (by decide : (0 : Fin 2) ≠ 1)
    (weight_nonneg z a hg) (weight_nonneg z a hF)
    (fun i => weight_nonneg z a (hq i)) hc hs hw k
  refine ⟨i, ?_⟩
  rw [table_repeated ν hS z a k (hq i).1 hg.1, table_repeated ν hS z a k hF.1 hg.1,
    windowed_flip, windowed_flip (.replicate k (weight z a F))]
  exact hi

/-- If F majorizes the average of a fixed finite family of translates,
one member of that family has no larger repeated moment than F. -/
theorem comparison (h : Input ν S z μ Δ) : Comparison μ := by
  intro r f F g hf hF hg hcover k
  obtain ⟨n, c, w, hc, hs, hw, he⟩ := hcover
  have ht (q : RealTest) : Tendsto (fun a => repeated (law ν S z a) k q g) atBot
      (𝓝 (repeated μ k q g)) :=
    (Complex.continuous_re.tendsto _).comp
      (tendsto_moment h.limit (List.replicate k q) (List.replicate k g))
  by_contra hn
  have hlt : ∀ᶠ a in (atBot : Filter Spacing), ∀ i : Fin n,
      repeated (law ν S z a) k F g < repeated (law ν S z a) k (shiftProbe (w i) f) g := by
    refine eventually_all.mpr fun i => (ht F).eventually_lt (ht _) (lt_of_not_ge fun hle => ?_)
    exact hn ⟨w i, (hw i).1, (hw i).2, hle⟩
  obtain ⟨a, ha⟩ := hlt.exists
  obtain ⟨i, hi⟩ := mesh_compare h.free h.raw z a k c w hf hF hg hc hs he
  exact (ha i).not_ge hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
