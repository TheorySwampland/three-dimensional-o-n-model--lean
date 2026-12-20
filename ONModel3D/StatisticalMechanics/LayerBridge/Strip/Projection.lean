module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Chart
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Torus

/-! The remaining finite-graph input concerns only the common projection
onto the complement of the two plane axes, os/vector/patch.md, lines 58–67.
For N = 2 the projected record has a single value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram LayerChain Prism
variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w u v : ℕ} {t : K → ℤ}
open Twist (graphWeight)
variable {β : ℝ} {ρ : T → ℝ}
open Twist (average connected conditional)
variable [Fintype T]
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Charge (Disc joined joinSpin)
open Activation (Record pr)
variable {N : ℕ+} {i j : Fin N} {E : ℝ}

def Projects (i j : Fin N) (β : ℝ) (p : Site →+ T) (k : Fin 3) (L w : ℕ)
    (t : K → ℤ) (E : ℝ) : Prop :=
  ∀ F : K → C(T → Disc i j,ℝ), (∀ b u, 0 ≤ F b u) →
    (∀ b u v, (∀ x ∈ region p k L (t b) (w+1), u x = v x) → F b u = F b v) →
    let m := (torusLaw N β p).toMeasure
    let z := ∏ b, ∫ σ, F b (project i j σ) ∂m
    Real.exp (-E) * z ≤ (∫ σ, ∏ b, F b (project i j σ) ∂m) ∧
      (∫ σ, ∏ b, F b (project i j σ) ∂m) ≤ Real.exp E * z

theorem projects_subsingleton (i j : Fin N) [Subsingleton (Disc i j)] (β : ℝ)
    (p : Site →+ T) (k : Fin 3) (L w : ℕ) (t : K → ℤ) :
    Projects i j β p k L w t 0 := by
  intro F _ _
  let V : T → Disc i j := fun _ => ⟨0,by simp [Metric.mem_closedBall]⟩
  have he (σ : T → Spin N) : project i j σ = V := Subsingleton.elim _ _
  simp only [he,integral_const,probReal_univ,one_smul,neg_zero,Real.exp_zero,one_mul,
    le_refl,and_self]

theorem projects_two (β : ℝ) (p : Site →+ T) (k : Fin 3) (L w : ℕ) (t : K → ℤ) :
    Projects (N := 2) 0 1 β p k L w t 0 := by
  let _ : IsEmpty (Charge.Residual (N := 2) 0 1) := ⟨by
    rintro ⟨x,hx,hy⟩
    change Fin 2 at x
    fin_cases x
    · exact hx rfl
    · exact hy rfl⟩
  exact projects_subsingleton _ _ β p k L w t

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
