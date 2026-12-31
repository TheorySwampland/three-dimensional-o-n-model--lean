module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Separate the residual factors in a marked forest into the two
collections charged at the end. No independence is required between
the ordinary magnetic legs and the mismatch products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

variable {α Ω : Type*}

/-- Products with disjoint supports, allowing an unused margin.
The empty product has no support requirement. -/
inductive Pack (r : Set α → (Ω → ℝ) → Prop) : Set α → (Ω → ℝ) → Prop
  | unit (U) : Pack r U 1
  | single {U X} : r U X → Pack r U X
  | enlarge {U V X} : U ⊆ V → Pack r U X → Pack r V X
  | join {U V X Y} : Disjoint U V → Pack r U X → Pack r V Y → Pack r (U ∪ V) (X*Y)

/-- The tests can include previously exposed private observations.
A residual carries either an ordinary leg or a group of mismatch
factors divided by its joint second-moment allowance. -/
structure Layout (α Ω : Type*) where
  test : Set α → (Ω → ℝ) → Prop
  leg : Set α → (Ω → ℝ) → Prop
  gap : Set α → (Ω → ℝ) → Prop
  unit : ∀ U, test U 1
  enlarge : ∀ {U V X}, U ⊆ V → test U X → test V X
  join : ∀ {U V X Y}, Disjoint U V → test U X → test V Y → test (U ∪ V) (X*Y)
  ordinary : ∀ {U X}, leg U X → test U X
  retained : ∀ {U X}, gap U X → test U X

variable {L : Layout α Ω} {U V : Set α} {X Y : Ω → ℝ}

abbrev Residue (L : Layout α Ω) := Pack (fun U X => L.leg U X ∨ L.gap U X)

theorem Residue.test (h : Residue L U X) : L.test U X := by
  induction h with
  | unit => exact L.unit _
  | single h => exact h.elim L.ordinary L.retained
  | enlarge h _ ih => exact L.enlarge h ih
  | join h _ _ ih ik => exact L.join h ih ik

theorem Residue.split (h : Residue L U X) :
    ∃ A B : Ω → ℝ, Pack L.leg U A ∧ Pack L.gap U B ∧ X = A*B := by
  induction h with
  | unit => exact ⟨1,1,.unit _,.unit _,(one_mul _).symm⟩
  | @single U X h =>
    rcases h with h|h
    · exact ⟨X,1,.single h,.unit _,(mul_one _).symm⟩
    · exact ⟨1,X,.unit _,.single h,(one_mul _).symm⟩
  | enlarge h _ ih =>
    obtain ⟨A,B,hA,hB,he⟩ := ih
    exact ⟨A,B,.enlarge h hA,.enlarge h hB,he⟩
  | join h _ _ ih ik =>
    obtain ⟨A,B,hA,hB,he⟩ := ih
    obtain ⟨C,D,hC,hD,hf⟩ := ik
    exact ⟨A*C,B*D,.join h hA hC,.join h hB hD,by rw [he,hf,mul_mul_mul_comm]⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Uniform joint bounds are needed separately on each collection. -/
def Second (μ : Measure Ω) (r : Set α → (Ω → ℝ) → Prop) : Prop :=
  ∀ {U X}, Pack r U X → MemLp X 2 μ ∧ (∫ ω, X ω ^ 2 ∂μ) ≤ 1

theorem Residue.bound (h : Residue L U X) (ha : Second μ L.leg) (hb : Second μ L.gap) :
    (∫ ω, X ω ∂μ) ≤ 1 := by
  obtain ⟨A,B,hA,hB,rfl⟩ := Residue.split h
  obtain ⟨ha₀,ha₁⟩ := ha hA
  obtain ⟨hb₀,hb₁⟩ := hb hB
  have hle := integral_mono ((ha₀.integrable_mul hb₀).const_mul (2:ℝ))
    (ha₀.integrable_sq.add hb₀.integrable_sq)
    (fun ω => by
      change 2*(A ω*B ω) ≤ A ω ^ 2 + B ω ^ 2
      linarith only [sq_nonneg (A ω-B ω)])
  simp only [Pi.add_apply,Pi.mul_apply] at hle
  rw [integral_const_mul,integral_add ha₀.integrable_sq hb₀.integrable_sq] at hle
  change (∫ ω, A ω * B ω ∂μ) ≤ 1
  linarith only [ha₁,hb₁,hle]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
