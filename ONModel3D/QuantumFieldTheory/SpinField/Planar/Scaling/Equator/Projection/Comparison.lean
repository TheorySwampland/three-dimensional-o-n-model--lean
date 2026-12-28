module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Leg

/-!
# An inequality on numerical vacuum readings

The source and the competitor are compact first-component windows.
On the left, every mixed Hermitian trial is evaluated directly with
the Wightman distributions. The comparison makes no reference to a
Hilbert-space realization or an operator algebra.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Inversion Complex MeasureTheory
open ClosedSubmodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {D D₀ : Set (Point 2)} {Δ c : ℝ}

/-- The real variational problem for one linear field. -/
def linearValue (Δ c : ℝ) (D : Set (Point 2)) (f : RealTest) : ℝ :=
  ⨆ g : {g : RealTest // Inside D g}, 2 * (∫ p, ordered Δ c f g.val p).im -
    (∫ p, ordered Δ c g.val g.val p).re

/-- A family of inequalities involving only scalar distributions. -/
def Comparison (W : JointDistribution 2 (Fin 2)) (Δ c : ℝ) (D D₀ : Set (Point 2)) : Prop :=
  ∀ f, Inside D₀ f → ∀ n : ℕ, ∀ u : Fin n → Trial D,
    Trial.value W f u ≤ linearValue Δ c D f

theorem linearValue_eq (ht : TwoPoint J Δ c) (D : Set (Point 2))
    {f : RealTest} (hf : HasCompactSupport ⇑f) :
    linearValue Δ c D f = optimum (I • leg J 0 f) (windows (leg J 0) D) := by
  have he (g : RealTest) (hg : Inside D g) :
      score (I • leg J 0 f) (leg J 0 g) =
      2 * (∫ p, ordered Δ c f g p).im - (∫ p, ordered Δ c g g p).re := by
    rw [score, inner_real_eq_re_inner, inner_smul_left, ← real_inner_self_eq_norm_sq,
      inner_real_eq_re_inner, conj_I, neg_mul, neg_re, I_mul_re, neg_neg,
      (ht f g hf hg.1).2, (ht g g hg.1 hg.1).2]
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨⟨g,hg⟩, rfl⟩
    exact ⟨⟨_, g, hg, rfl⟩, he g hg⟩
  · rintro ⟨⟨_, g, hg, rfl⟩, rfl⟩
    exact ⟨⟨g,hg⟩, (he g hg).symm⟩

theorem comparison_iff (hr : J.IsRegular) (had : ∀ a, J.adjoint a = a)
    (hw : J.Represents W) (ht : TwoPoint J Δ c) :
    Comparison W Δ c D D₀ ↔
      NoGain J D D₀ (Submodule.span ℝ (trials J D) : Set E) := by
  constructor
  · intro h f hf y hy
    obtain ⟨n, u, rfl⟩ := Trial.polynomial_of_mem hy
    rw [Trial.value_eq hr had hw, ← linearValue_eq ht D hf.1]
    exact h f hf n u
  · intro h f hf n u
    rw [← Trial.value_eq hr had hw, linearValue_eq ht D hf.1]
    exact h f hf _ (Trial.polynomial_mem u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
