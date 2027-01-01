module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite exterior cylinder is multiplied with the inserted table at the letter level, allowing overlap. Its reading is the joint product with the chosen finite column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

open MeasureTheory
open Product (indices groupedSeries)

variable {D : Finset Site} {law : Letter.Pattern A → Jet ℂ n}
    (hl : ∀ t, jetRead a M (lower a M ψ)
      (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = law t)
local notation "Φ" => jetRead a M (lower a M ψ)

def test (f : (↥D → A) → ℝ) (z : Letter.Pattern A → Jet ℂ n) :=
  ∑ y, algebraMap ℝ (Jet ℂ n) (f y) * z ⟨D,y⟩

theorem multiply_test (f : (↥D → A) → ℝ) (z : regular v.fixed)
    (hz : ⇑z.val =ᵐ[v.q.toMeasure] f ∘ D.restrict) :
    (embed z : Test) = ∑ y, (C (f y) : R) • (embed (event v ⟨D,y⟩) : Test) := by
  refine Written.expand (X := D) (g := fun y => C (f y)) ?_
  intro d
  rw [term_embed]
  by_cases hd : d = 0
  · subst d
    simp only [ite_true,coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
    exact Lp.ext (hz.trans (Meet.Terminal.evaluate_word v.q D f).symm)
  simp only [coeff_C,hd,ite_false]
  simp [Meet.Reading.Tests.expand]

include hl in
theorem insert_test (f : (↥D → A) → ℝ) (z : regular v.fixed)
    (hz : ⇑z.val =ᵐ[v.q.toMeasure] f ∘ D.restrict)
    {H : Fin r → Test} {g : Fin r → (↥(box N) → A) → R}
    (hw : ∀ i, Written (H i) (g i)) (y : Site) :
    test f (insertAt law (combine a M ψ u g) y) =
    ∑ i, u i * Φ (a.eval M (Pair.raw s y (embed z) (H i))) := by
  rw [test,multiply_test f z hz]
  have he (l : ↥D → A) :
      insertAt law (combine a M ψ u g) y ⟨D,l⟩ =
        ∑ i, u i * Φ (a.eval M (Pair.raw s y (embed (event v ⟨D,l⟩)) (H i))) := by
    have hm := measure_mix a M Φ hl H g hw u y ⟨D,l⟩ 0
    change insertAt law (combine a M ψ u g) y ⟨D,l⟩ = _ at hm
    refine hm.trans (sum_congr rfl fun i _ => ?_)
    rw [Pair.raw_apply,LocalTest.blend_comm,LocalTest.blend_embed,event_multiply,
      observe,fine,pow_zero,one_apply_eq_self]
  simp only [he,map_sum,mul_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,
    c_eq_algebraMap,AlgHom.commutes]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
