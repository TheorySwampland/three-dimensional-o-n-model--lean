module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Label
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A common bound on compact separated configurations controls the Bochner integrands for each fixed magnetic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Multiple.Expansion.Window
open Insertion.Radial (Good state)
open Stress.Shear.Net.Window (mass)

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

/-- No bound near the collision set is used in this comparison. -/
def CompactBound (l : Filter I) (k : I → Kernel 2) (δ : I → ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin 2) (S : Set (Config 2 n)), IsCompact S → (∀ y ∈ S, Good y) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ y ∈ S,
      ‖state (magneticExtension (k i)) (δ i) a y‖ ≤ C

theorem mass_continuous (w : Word) : Continuous (Window.mass w.f) := by
  unfold Window.mass
  fun_prop

theorem mass_compact (w : Word) : HasCompactSupport (Window.mass w.f) :=
  (isCompact_pi_infinite (s := fun i => tsupport ⇑(w.f i)) w.valid.compact).of_isClosed_subset
    (isClosed_tsupport _) w.valid.support

theorem CompactBound.envelope (h : CompactBound l k δ) (w : Word) :
    ∃ F : Config 2 w.n → ℝ, Integrable F ∧
      ∀ᶠ i in l, ∀ y, ‖Window.mass w.f y‖ * ‖state (magneticExtension (k i)) (δ i) w.l y‖ ≤ F y := by
  obtain ⟨C,hC,hb⟩ := h _ w.l _ (mass_compact w)
    (fun _ hy => w.valid.good (w.valid.support hy))
  refine ⟨fun y => ‖Window.mass w.f y‖ * C,
    ((mass_continuous w).integrable_of_hasCompactSupport (mass_compact w)).norm.mul_const C,?_⟩
  filter_upwards [hb] with i hi y
  by_cases hy : Window.mass w.f y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (hi y (subset_tsupport _ hy)) (norm_nonneg _)

theorem CompactBound.norm (h : CompactBound l k δ) (w : Word) :
    ∃ C : ℝ, ∀ᶠ i in l, ‖w.vector (magneticExtension (k i)) (δ i)‖ ≤ C := by
  obtain ⟨F,hF,hb⟩ := h.envelope w
  refine ⟨∫ y, F y,?_⟩
  filter_upwards [hb] with i hi
  refine norm_integral_le_of_norm_le hF (.of_forall fun y => ?_)
  rw [norm_smul]
  exact hi y

variable {v : ∀ i, Hall (k i) (δ i)} {v₀ : Hall K Δ}

open scoped Topology

def Weak (l : Filter I) (v : ∀ i, Hall (k i) (δ i)) (v₀ : Hall K Δ) : Prop :=
  (∃ C : ℝ, ∀ᶠ i in l, ‖v i‖ ≤ C) ∧ ∀ w : Network.Flow.Cut.Label,
    Tendsto (fun i => ⟪v i,point (k i) (δ i) w⟫) l (𝓝 ⟪v₀,point K Δ w⟫)

theorem Weak.against {n : ℕ} (h : Weak l v v₀) (a : Fin n → Fin 2)
    {x : Config 2 n} (hx : Good x) :
    Tendsto (fun i => ⟪v i,state (magneticExtension (k i)) (δ i) a x⟫) l
      (𝓝 ⟪v₀,state (magneticExtension K) Δ a x⟫) := by
  have he := h.2 (Network.Flow.Cut.label (hx.word a))
  simp only [point,Insertion.Radial.vector_eq_state] at he
  exact he

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
