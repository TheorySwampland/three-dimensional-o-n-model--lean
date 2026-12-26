module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Estimate
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Parameter

/-! An integrated bound for the cost after conditioning on all exterior data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


open Five.Path (gap radial)
variable {t D C : ℝ}

def second (D t : ℝ) (d : V → ℝ) :=
  Path.second P.u P.v P.J P.s d D t (strong t) (threshold t)

theorem second_eq (D t : ℝ) (d : V → ℝ) :
    P.second D t d = 4 * (D*t^2*Fintype.card V / strong t) +
      4096 * P.harmonic (strong t) d / threshold t ^ 2 +
      2*threshold t * P.displacement d := rfl

theorem second_nonneg (hD : 0 ≤ D) (ht : 0 < t) {d : V → ℝ} (h : Box d) :
    0 ≤ P.second D t d := by
  have h₁ : 0 ≤ P.displacement d := Path.gap_nonneg h P.ferro P.s
  have h₂ : 0 ≤ P.harmonic (strong t) d := Path.field_nonneg h P.ferro (strong_pos ht).le
  have := threshold_pos ht
  have := strong_pos ht
  rw [P.second_eq]
  positivity

theorem int_second (D t : ℝ) :
    Integrable (fun η => P.second D t (P.total η)) P.γ :=
  ((integrable_const _).add (((P.int_harmonic (strong t)).const_mul 4096).div_const
    (threshold t^2))).add (P.int_displacement.const_mul (2*threshold t))

theorem second_integral (D t : ℝ) :
    (∫ η, P.second D t (P.total η) ∂P.γ) =
      4 * (D*t^2*Fintype.card V / strong t) +
      4096 * (∫ η, P.harmonic (strong t) (P.total η) ∂P.γ) / threshold t ^ 2 +
      2*threshold t * (∫ η, P.displacement (P.total η) ∂P.γ) := by
  let A := 4 * (D*t^2*Fintype.card V / strong t)
  have h₁ := ((P.int_harmonic (strong t)).const_mul 4096).div_const (threshold t^2)
  have h₂ := P.int_displacement.const_mul (2*threshold t)
  simp only [P.second_eq]
  have h₃ : Integrable (fun η => A + 4096 * P.harmonic (strong t) (P.total η) / threshold t^2)
      P.γ := (integrable_const A).add h₁
  rw [integral_add h₃ h₂]
  rw [integral_add (integrable_const A) h₁,integral_const,probReal_univ,one_smul,
    integral_div,integral_const_mul,integral_const_mul]

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
