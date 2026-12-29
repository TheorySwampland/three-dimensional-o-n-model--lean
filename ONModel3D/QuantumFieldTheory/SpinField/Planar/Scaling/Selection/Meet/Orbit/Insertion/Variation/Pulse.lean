module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Pulse.Jet

/-! An actual one-coordinate perturbation can appear at most once below
twice its degree. Read the coefficient of the product on the unit test
to recover the translated potential insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (potential_moderate)

open MvPowerSeries

variable [DecidableEq ι] {a d : ι →₀ ℕ} {k : Row ι hk} {f : regular hk}

theorem pulse (e : Estimates hk) {a : ι →₀ ℕ} {h k : Row ι hk} {f : regular hk}
    (h₀ : h 0 = 0) (k₀ : k 0 = 0) (ha : a ≠ 0)
    (hk' : ∀ b, k b = h b + if b=a then f else 0) (d : ι →₀ ℕ)
    (hd : d.degree < 2*a.degree) :
    (boltzmann e k k₀).entry d = (boltzmann e h h₀).entry d +
      jump a (fun b => times ((boltzmann e h h₀).entry b) f) d := by
  let u : regular hk := ⟨_,regular_one e⟩
  let w := boltzmann e h h₀
  have hu (g : regular hk) : multiply g u = g :=
    (times_comm _ _).trans (LinearMap.congr_fun (multiply_one e) g)
  have h₁ : Prefix d.degree (boltzmann e (spoke a f) (spoke_zero ha f)).operator
      (1 + monomial a (multiply f)) := by
    intro b hb
    rw [boltzmann_operator _ _ _ _ _ le_rfl]
    exact spoke_jet f ha (hb.trans_lt hd)
  have h₂ : Prefix d.degree w.operator w.operator := fun _ _ => rfl
  have he : coeff d (boltzmann e k k₀).operator =
      coeff d (w.operator * (1 + monomial a (multiply f))) := by
    have heq : k = h + spoke a f := funext hk'
    subst k
    rw [boltzmann_add e _ _ h₀ (spoke_zero ha f)]
    exact (h₂.mul h₁) d le_rfl
  rw [mul_add,mul_one,map_add,coeff_mul_monomial] at he
  refine (hu _).symm.trans ?_
  change coeff d (boltzmann e k k₀).operator u = _
  rw [he,LinearMap.add_apply]
  change multiply (w.entry d) u + _ = w.entry d + _
  rw [hu]
  apply congrArg (w.entry d + ·)
  rw [jump]
  split
  · change multiply (w.entry (d-a)) (multiply f u) = times (w.entry (d-a)) f
    rw [hu]
    rfl
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
