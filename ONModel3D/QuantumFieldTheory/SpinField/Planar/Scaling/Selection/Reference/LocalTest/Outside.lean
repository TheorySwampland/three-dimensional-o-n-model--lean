module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Density

/-! Check every order of a conditional equality against finite words avoiding the missing letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Action Action.Series
open scoped RealInnerProductSpace

variable {ι : Type*} {e : Estimates hk} (w : Density ι e)

theorem Density.outside {S : Finset Site} (x : ↥S → A)
    (d : ι →₀ ℕ) : Commute (coeff d w.operator) ((label (hk := hk)).mark S x) :=
  LinearMap.ext (multiply_cut S x (w.entry d))

variable [Fintype ι] [DecidableEq ι]

theorem Density.repeated (i : Site) (z : Series ι (regular hk)) :
    lift (w.gamma i) (lift (w.gamma i) z) = lift (w.gamma i) z :=
  normalized_twice w.operator_zero (eliminate_square e i) z

theorem Density.skip {i : Site} {S : Finset Site} (hi : i ∉ S) (x : ↥S → A)
    (z : Series ι (regular hk)) :
    lift (w.gamma i) (linear ((label (hk := hk)).mark S x) z) =
      linear ((label (hk := hk)).mark S x) (lift (w.gamma i) z) :=
  normalized_mask w.operator_zero (LinearMap.ext (eliminate_flag e hi x)) (w.outside x) z

def Density.report (S : Finset Site) (x : ↥S → A) (z : Series ι (regular hk)) (d : ι →₀ ℕ) :=
  ⟪(Hilbert.tests q).word S x,(Series.term d (operate w.operator z)).val⟫

theorem Density.report_eq (i : Site) (z u : Series ι (regular hk)) :
    lift (w.gamma i) z = lift (w.gamma i) u ↔
      ∀ S : Finset Site, i ∉ S → ∀ x d, w.report S x z d = w.report S x u d := by
  change operate (normalized (eliminate e i) w.operator) z = operate (normalized (eliminate e i) w.operator) u ↔ _
  rw [normalized_same w.operator_zero]
  constructor
  · intro h S hi x d
    have he := congrArg (Series.term d) h
    rw [term_linear,term_linear] at he
    exact (condition_inner hi x _).symm.trans ((congrArg
      (fun f : regular hk => ⟪(Hilbert.tests q).word S x,f.val⟫) he).trans (condition_inner hi x _))
  intro h
  apply Series.ext
  intro d
  rw [term_linear,term_linear]
  exact Subtype.ext (condition_eq fun S hi x => h S hi x d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
