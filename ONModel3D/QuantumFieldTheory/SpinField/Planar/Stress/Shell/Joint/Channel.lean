module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Pin

/-!
# Conditional densities between two sections of an arm

Only an upper bound by a product of different reference marginals is
required. The first ratio changes the input marginal. Its expectation
is one. The second ratio reads the output against the cut marginal.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint


/-- The input law is the marginal on the inner section of the uncut arm.
The two reference laws are those after cutting between the sections. -/
structure Channel (I : Type) [Fintype I] [DecidableEq I] where
  site : Finset I
  inner : Finset I
  outer : Finset I
  inside : inner ⊆ site
  outside : outer ⊆ site
  separate : Disjoint outer inner
  weight : Table I
  localWeight : Reads weight site
  positive : Positive weight
  source : Table I
  target : Table I
  source_pos : Positive source
  target_pos : Positive target
  cost : ℝ
  cost_pos : 0 < cost
  cut : ∀ a, marginal (outer ∪ inner) weight a ≤
    cost * marginal outer target a * marginal inner source a

namespace Channel

variable {I : Type} [Fintype I] [DecidableEq I] (c : Channel I)

def output := marginal c.outer c.target
def input := marginal c.inner c.weight
def ratio (b : I → Circle) := marginal c.inner c.source b / c.input b
def kernel (a b : I → Circle) := given c.outer c.inner c.weight a b / c.output a

theorem positive_output : Positive c.output := c.target_pos.margin _
theorem positive_input : Positive c.input := c.positive.margin _
theorem positive_ratio : Positive c.ratio := by
  have hs := c.source_pos.margin c.inner
  exact ⟨hs.cont.div c.positive_input.cont (fun z => (c.positive_input.pos z).ne'),
    fun z => div_pos (hs.pos z) (c.positive_input.pos z)⟩

theorem kernel_pos (a b : I → Circle) : 0 < c.kernel a b :=
  div_pos (given_pos _ _ c.positive.cont c.positive.pos a b) (c.positive_output.pos _)

theorem continuous_kernel :
    Continuous (fun p : (I → Circle) × (I → Circle) => c.kernel p.1 p.2) := by
  have hj : Continuous (fun p : (I → Circle) × (I → Circle) =>
      joint c.outer c.inner c.weight p.1 p.2) :=
    (continuous_pinned _ c.positive.cont).comp (continuous_fixAngles c.outer)
  exact (hj.div ((continuous_pinned _ c.positive.cont).comp continuous_snd)
    (fun p => (pinned_pos _ c.positive.cont c.positive.pos p.2).ne')).div
      (c.positive_output.cont.comp continuous_fst) (fun p => (c.positive_output.pos _).ne')

theorem reads_output : Reads c.output c.outer := reads_margin _ _

theorem reads_ratio : Reads c.ratio c.inner := by
  intro a b h
  unfold ratio input
  rw [reads_margin _ c.source _ _ h, reads_margin _ c.weight _ _ h]

theorem reads_kernel (b : I → Circle) : Reads (fun a => c.kernel a b) c.outer := by
  intro x y h
  exact congrArg₂ (· / ·) (reads_source c.outer c.inner c.weight b x y h) (c.reads_output x y h)

theorem ratio_average : average c.weight c.ratio = 1 := by
  rw [← integral_marginal c.positive.cont c.positive_ratio.cont c.reads_ratio]
  change ∫ z, (marginal c.inner c.source z / c.input z) * c.input z ∂XY.product I = 1
  simp_rw [div_mul_cancel₀ _ (c.positive_input.pos _).ne']
  exact c.source_pos.mass _

theorem kernel_mul (a b : I → Circle) :
    c.kernel a b * c.output a = given c.outer c.inner c.weight a b :=
  div_mul_cancel₀ _ (c.positive_output.pos a).ne'

theorem kernel_le (a b : I → Circle) : c.kernel a b ≤ c.cost * c.ratio b := by
  have h1 : marginal c.outer c.target (fixAngles c.outer a b) = c.output a :=
    reads_margin _ _ _ _ fun _ hi => ite_eq_left hi
  have h2 : marginal c.inner c.source (fixAngles c.outer a b) = marginal c.inner c.source b :=
    reads_margin _ _ _ _ fun _ hi => ite_eq_right (Finset.disjoint_right.mp c.separate hi)
  have h3 : marginal (c.outer ∪ c.inner) c.weight (fixAngles c.outer a b) =
      c.kernel a b * c.output a * c.input b := by
    rw [kernel_mul, input, marginal, marginal, ← mul_div_assoc,
      given_mul _ _ c.positive.cont c.positive.pos]
    rfl
  have h := c.cut (fixAngles c.outer a b)
  rw [h1, h2, h3, mul_right_comm _ (c.output a), mul_right_comm c.cost,
    mul_le_mul_iff_left₀ (c.positive_output.pos a)] at h
  rwa [ratio, ← mul_div_assoc, le_div_iff₀ (c.positive_input.pos b)]

end Channel

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
