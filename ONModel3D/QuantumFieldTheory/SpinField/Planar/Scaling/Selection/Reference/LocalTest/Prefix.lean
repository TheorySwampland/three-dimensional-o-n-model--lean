module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Weighted

/-! Both the finite numerator and the inverse denominator depend only on the requested initial orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries
open scoped Classical

section
variable {ι R : Type*} [DecidableEq ι] [Ring R] {m : ℕ}
    {a b u v : MvPowerSeries ι R}

/-- A comparison on a finite total-degree jet, including nonlinear changes in the denominator. -/
def Prefix (m : ℕ) (a b : MvPowerSeries ι R) :=
  ∀ d : ι →₀ ℕ, d.degree ≤ m → coeff d a = coeff d b

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem Prefix.mul (ha : Prefix m a b) (hu : Prefix m u v) :
    Prefix m (a*u) (b*v) := by
  intro d hd
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun c hc => ?_
  have he := mem_antidiagonal.mp hc
  rw [ha c.1 ((Finsupp.degree_mono (le_self_add.trans_eq he)).trans hd),
    hu c.2 ((Finsupp.degree_mono (le_add_self.trans_eq he)).trans hd)]

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem Prefix.unit (ha : Prefix m a b) :
    Prefix m (invOfUnit a 1) (invOfUnit b 1) := by
  intro d hd
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    rw [coeff_invOfUnit,coeff_invOfUnit]
    split
    · rfl
    refine congrArg (fun a : R => -(↑((1:Rˣ)⁻¹) : R) * a) (sum_congr rfl fun c hc => ?_)
    split
    · rename_i he
      have hv := mem_antidiagonal.mp hc
      rw [ha c.1 ((Finsupp.degree_mono (le_self_add.trans_eq hv)).trans hd),
        ih c.2 he ((Finsupp.degree_mono he.le).trans hd)]
    rfl

end

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}
    {w z : Density ι e} {m : ℕ}

omit [DecidableEq ι] in
theorem Density.prefix (hw : ∀ d : ι →₀ ℕ, d.degree ≤ m → w.entry d = z.entry d) :
    Prefix m w.operator z.operator :=
  fun d hd => congrArg multiply (hw d hd)

omit [DecidableEq ι] in
theorem Density.posterior_prefix
    (hw : ∀ d : ι →₀ ℕ, d.degree ≤ m → w.entry d = z.entry d) (S : Finset Site) :
    Prefix m (w.posterior S) (z.posterior S) := by
  have hu : ∀ d : ι →₀ ℕ, d.degree ≤ m → (w.image S).entry d = (z.image S).entry d :=
    fun d hd => congrArg (finite_step e S) (hw d hd)
  exact (Density.prefix hu).unit.mul ((show Prefix m (C (finite_step e S))
    (C (finite_step e S)) from fun _ _ => rfl).mul (Density.prefix hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
