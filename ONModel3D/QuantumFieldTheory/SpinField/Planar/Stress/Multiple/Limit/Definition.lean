module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Pointwise

/-!
# The limit on the positive orthant of physical widths
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Expansion.Compact (packed Shrinks Pointwise)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

def positive (k : ℕ) : Filter (Fin k → ℝ) :=
  𝓝[Set.pi Set.univ (fun _ : Fin k => Set.Ioi (0:ℝ))] (0 : Fin k → ℝ)

theorem tendsto_positive {α : Type*} {p : Filter α} {w : α → Fin k → ℝ}
    (h : ∀ i, Tendsto (fun j => w j i) p (𝓝[>] 0)) : Tendsto w p (positive k) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr
    (fun i => (tendsto_nhdsWithin_iff.mp (h i)).1), ?_⟩
  have he : ∀ᶠ j in p, ∀ i, w j i ∈ Set.Ioi 0 :=
    eventually_all.mpr fun i => (tendsto_nhdsWithin_iff.mp (h i)).2
  exact he.mono fun j hj i _ => hj i

theorem tendsto_equal (k : ℕ) :
    Tendsto (fun r : ℝ => fun _ : Fin k => r) (𝓝[>] 0) (positive k) :=
  tendsto_positive fun _ => tendsto_id

instance positive_neBot (k : ℕ) : (positive k).NeBot := (tendsto_equal k).neBot

theorem coord_tendsto (i : Fin k) :
    Tendsto (fun w : Fin k → ℝ => w i) (positive k) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_apply i).tendsto
    (0 : Fin k → ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
  exact (show ∀ᶠ w in positive k, w ∈ Set.pi Set.univ (fun _ : Fin k => Set.Ioi (0:ℝ)) from
    self_mem_nhdsWithin).mono fun w hw => hw i (Set.mem_univ i)

def limit (K : Kernel 2) (Δ B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    (v : Config 2 (k+m)) : ℝ :=
  limUnder (positive k) fun w => packed K Δ B A w l v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
