module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Poisson
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Compatibility

/-! The signed law on the common test space gives all finite word
coefficients. The two exterior identities for the actual posterior
force the same word series to be carried by the channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test

open Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Module MvPowerSeries
open Meet.Restart.Layer (unitTest average eliminate_mean)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular eliminate label)
open scoped Classical

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    [DecidableEq ι] {Q : Series ι (Dual ℝ (regular hk))}
    {F b : ι → MvPowerSeries ι ℝ} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (e : Estimates hk)

def words (Q : Series ι (Dual ℝ (regular hk))) : Pattern A → MvPowerSeries ι ℝ :=
  fun x => reading Q (embed ((label (hk := hk)).mark x.1 x.2 (unitTest e)))

theorem marginal (Q : Series ι (Dual ℝ (regular hk))) : Projective (words e Q) := by
  intro S U h x
  let M := label (hk := hk)
  have he := (M.events ι).marginal h x (embed (unitTest e))
  simp only [M.embed] at he
  simp only [words,← map_sum]
  exact congrArg (reading Q) he

theorem origin (h : term 0 Q = average hk) (x : Pattern A) :
    constantCoeff (words e Q x) = frequency q x := by
  rw [← coeff_zero_eq_constantCoeff_apply,words,reading,value_embed,h]
  unfold unitTest
  rw [LocalTest.label_one e]
  exact (source hk).law_word _ _

variable [Fintype ι]

theorem law (hT : T 0 = LocalTest.reverse e)
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (h₁ : ∀ d, d ≠ 0 → T d (unitTest e) = 0) :
    ∃ Q, Law F T (average hk) (unitTest e) Q := by
  have h : Poisson (T 0) (green e) (average hk) (unitTest e) := by rw [hT]; exact poisson e
  exact h.law hz hd h₁

theorem carries (hT : T 0 = LocalTest.reverse e)
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst (step F) (b i) = X i)
    (h₁ : ∀ d, d ≠ 0 → T d (unitTest e) = 0) (hl : Law F T (average hk) (unitTest e) Q)
    {u : Site → LocalTest.Density ι e} (hu : LocalTest.Agreement b T u)
    (hi : Meet.Mixing.Interior K) (hm : 2 ≤ width m) : Carries K (words e Q) F := by
  obtain ⟨hc,hx⟩ := hu.posterior hi hm
  have hp : Poisson (T 0) (green e) (average hk) (unitTest e) := by rw [hT]; exact poisson e
  have hs (x) (he : eliminate e 0 x = 0) : eliminate e 0 (LocalTest.reverse e x) = 0 := by
    rw [← hT,← (u 0).gamma_zero 0]
    exact stable hc hb (by rw [(u 0).gamma_zero]; exact he)
  refine hl.carries hp hc hx hz hd hb hab ?_ ?_ ?_ h₁
  · intro x
    rw [(u 0).gamma_zero]
    exact eliminate_mean e 0 x
  · rw [hT]
    exact commute e
  · rw [(u 0).gamma_zero]
    exact erased e hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test
end
