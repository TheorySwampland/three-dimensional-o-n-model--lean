module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Perturbation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Mass

/-! A single coefficientwise limit of the finite weighted posteriors
supplies both the centered block step and the law on the original
tests. The tests are indexed by all finite words simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test

open Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Module MvPowerSeries
open Meet.Restart.Layer (unitTest block advance)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular Approaches weight_box)
open scoped Classical

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    [DecidableEq ι] [Fintype ι] (e : Estimates hk)
    {T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk)}

def Predicts (e : Estimates hk)
    (T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk)) : Prop :=
  ∀ x (hx : term 0 x = 0), Approaches (weight_box e x hx) (fun n => cubes.box n) (T x)

omit [DecidableEq ι] [Fintype ι] in
theorem select
    (h : ∀ x : Series ι (regular hk), ∀ hx : term 0 x = 0,
      ∃ U, Approaches (weight_box e x hx) (fun n => cubes.box n) U) :
    ∃ T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk), Predicts e T := by
  let T (x : Series ι (regular hk)) := if hx : term 0 x = 0 then (h x hx).choose else 0
  refine ⟨T,fun x hx => ?_⟩
  unfold T
  rw [dite_eq_left hx]
  exact (h x hx).choose_spec

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (hh : Homogeneous q)
    (I : E →ₗ[ℝ] regular hk) (C : regular hk →ₗ[ℝ] E)
    {G : Module.End ℝ E} {U : ι → E} {J : ι → E →ₗ[ℝ] ℝ}

def motion (T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (w : Series ι E) : Series ι E :=
  linear C (lift (Center.average T (linear I w)) (linear ((block hk hh).comp I) w))

theorem expansion (h : Predicts e T) (hi : Meet.Mixing.Interior K) (hm : 2 ≤ width m)
    (hp : Splits (C.comp ((advance hh e).comp I)) U J G) :
    ∃ W F b Q, Graph U J (motion hh I C T) W F ∧
      (∀ i, constantCoeff (b i) = 0) ∧ (∀ i, subst (step F) (b i) = X i) ∧
      (∀ i, subst b (step F i) = X i) ∧
      Law F (T (linear I W)) (Meet.Restart.Layer.average hk) (unitTest e) Q ∧
      Projective (words e Q) ∧ (∀ x, constantCoeff (words e Q x) = frequency q x) ∧
      ∀ u : Site → LocalTest.Density ι e, LocalTest.Agreement b (T (linear I W)) u →
        Carries K (words e Q) F := by
  obtain ⟨W,F,hW⟩ := (LocalTest.predicts h).integrated I ((block hk hh).comp I) C hp
  have hT := h (linear I W) (by rw [term_linear,hW.origin,map_zero])
  have h₁ (d) (hd : d ≠ 0) : T (linear I W) d (unitTest e) = 0 :=
    (hT.fixed d).trans (ite_eq_right hd)
  obtain ⟨b,hb,hab,hba⟩ := inverse hW.zero hW.flat
  obtain ⟨Q,hQ⟩ := law e hT.start hW.zero hW.flat h₁
  exact ⟨W,F,b,Q,hW,hb,hab,hba,hQ,marginal e Q,origin e hQ.initial,
    fun _ hu => carries e hT.start hW.zero hW.flat hb hab h₁ hQ hu hi hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test
end
