module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Bound

/-! The common exterior probability of the two twisted tables. -/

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

/-- Four distinct spin axes on the same finite system with a fixed twist. -/
structure Table (N : ℕ+) (V E : Type) where
  a : Fin N
  b : Fin N
  c : Fin N
  d : Fin N
  axes : Distinct a b c d
  u : E → V
  v : E → V
  J : E → ℝ
  ferro : ∀ e, 0 ≤ J e
  s : E → ℝ

namespace Table

variable (P : Table N V E)

abbrev total := Moment.total P.a P.b P.c P.d (V := V)
abbrev out := Moment.exterior P.a P.b P.c P.d P.u P.v P.J
abbrev w := Moment.weight P.a P.b P.c P.d P.u P.v P.J P.s
abbrev H := exchange (N := N) P.u P.v P.J
abbrev positive := plus P.u P.v P.J P.s
abbrev negative := minus P.u P.v P.J P.s
abbrev common := base P.u P.v P.J

def Z := ∫ η, P.w η ∂prior V N
def γ : Measure (V → Spin N) :=
  (prior V N).withDensity fun η => ENNReal.ofReal (P.w η / P.Z)

theorem w_cont : Continuous P.w := Moment.continuous_weight _ _ _ _ _ _ _ _
theorem w_pos (η) : 0 < P.w η := Moment.weight_pos _ _ _ _ _ _ P.ferro _ η

theorem Z_pos : 0 < P.Z := by
  have h := integral_exp_pos (μ := prior V N) (f := fun η => Real.log (P.w η))
    ((P.w_cont.log (fun η => (P.w_pos η).ne')).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _))
  simpa only [Real.exp_log (P.w_pos _),Z] using h

theorem integral_γ (f : (V → Spin N) → ℝ) :
    ∫ η, f η ∂P.γ = (∫ η, P.w η * f η ∂prior V N) / P.Z := by
  have hm := (P.w_cont.div_const P.Z).measurable.ennreal_ofReal
  rw [γ,integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (div_pos (P.w_pos _) P.Z_pos).le,
    div_mul_eq_mul_div,integral_div]

instance prob : IsProbabilityMeasure P.γ := by
  have he := P.integral_γ (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def] at he
  change (P.γ Set.univ).toReal = P.Z / P.Z at he
  rw [div_self P.Z_pos.ne'] at he
  have hh : P.γ Set.univ ≠ ⊤ := by
    intro hu; rw [hu,ENNReal.toReal_top] at he; exact zero_ne_one he
  exact ⟨by rw [← ENNReal.ofReal_toReal hh,he,ENNReal.ofReal_one]⟩

theorem ae_box : ∀ᵐ η ∂P.γ, Box (P.total η) :=
  (withDensity_absolutelyContinuous _ _).ae_le (Moment.ae_box P.axes)

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
