module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Formal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Multiply

/-! Normalize an all-moment local weight at every formal order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory MvPowerSeries Action Action.Series

variable {ι : Type*} (e : Estimates hk)

/-- A local formal density with unperturbed coefficient one.
All higher terms are genuine letter tests with every finite moment. -/
structure Density (ι : Type*) (e : Estimates hk) where
  entry : (ι →₀ ℕ) → regular hk
  initial : entry 0 = ⟨_,regular_one e⟩

theorem multiply_one : multiply (hk := hk) ⟨_,regular_one e⟩ = 1 := by
  apply LinearMap.ext
  intro g
  apply Subtype.ext
  refine Lp.ext ?_
  have ha : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] Set.univ.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _)
  refine (times_ae ⟨_,regular_one e⟩ g).trans ?_
  filter_upwards [ha] with z hz
  change ((Hilbert.tests q).one z) * (g.val z) = g.val z
  simp [hz]

theorem eliminate_square (i : Site) : eliminate e i * eliminate e i = eliminate e i :=
  LinearMap.ext (eliminate_idem e i)

namespace Density

variable {e} (w : Density ι e)

def operator : MvPowerSeries ι (Module.End ℝ (regular hk)) := fun d => multiply (w.entry d)

theorem operator_zero : constantCoeff w.operator = 1 := by
  change multiply (w.entry 0) = _
  rw [w.initial,multiply_one e]

def gamma (i : Site) (d : ι →₀ ℕ) : Module.End ℝ (regular hk) :=
  coeff d (normalized (eliminate e i) w.operator)

theorem gamma_zero (i : Site) : w.gamma i 0 = eliminate e i := by
  rw [gamma,coeff_zero_eq_constantCoeff_apply,normalized_initial w.operator_zero]

variable [Fintype ι] [DecidableEq ι]

theorem gamma_one (i : Site) (d : ι →₀ ℕ) :
    w.gamma i d ⟨_,regular_one e⟩ = if d = 0 then ⟨_,regular_one e⟩ else 0 := by
  let u : regular hk := ⟨_,regular_one e⟩
  have hu : eliminate e i u = u := Subtype.ext (condition_one i)
  have hx := normalized_fixed w.operator_zero (eliminate_square e i)
    (Series.embed u) ((linear_embed _ _).trans (congrArg Series.embed hu))
  have ht := congrArg (Series.term d) hx
  rw [operate,lift_embed,term_embed] at ht
  exact ht

end Density

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
