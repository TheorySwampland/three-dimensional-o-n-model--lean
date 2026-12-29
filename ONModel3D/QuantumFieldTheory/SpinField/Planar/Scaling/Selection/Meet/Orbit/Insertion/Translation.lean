module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Translation.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AllMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Perturbation
import Mathlib.Tactic.Linarith

/-! # Translation of the full graded reading

Each drift insertion is summed absolutely over the fine lattice.
Induction on degree transports both members of the connected pair,
and the shifted lattice sum is then reindexed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Translation

open StatisticalMechanics Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Variation

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type*} [DecidableEq ι] {h : Row ι hk} {h₀ : h 0 = 0}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}


open Restart.Layer (shiftMap shift_add translate translate_ae shiftMap_apply shift_preserves)

private theorem shift_times (hh : Homogeneous q) (u : Site) (f g : regular hk) :
    shiftMap hk hh u (times f g) = times (shiftMap hk hh u f) (shiftMap hk hh u g) := by
  refine Subtype.ext (Lp.ext ?_)
  refine (translate_ae hh u _).trans ?_
  refine ((shift_preserves hh u).quasiMeasurePreserving.ae_eq_comp (times_ae f g)).trans ?_
  refine EventuallyEq.trans ?_ (times_ae (shiftMap hk hh u f) (shiftMap hk hh u g)).symm
  filter_upwards [translate_ae hh u f.val,translate_ae hh u g.val] with x hx hy
  exact congrArg₂ (· * ·) hx.symm hy.symm

private theorem transport (hh : Homogeneous q) (u : Site) (d : ι →₀ ℕ)
    (ih : ∀ a : ι →₀ ℕ, a.degree ≤ d.degree → ∀ y : regular hk,
      T a (shiftMap hk hh (width m • u) y) = shiftMap hk hh u (T a y))
    (f g : regular hk) :
    covariance T (shiftMap hk hh (width m • u) f) (shiftMap hk hh (width m • u) g) d =
      shiftMap hk hh u (covariance T f g d) := by
  rw [covariance,covariance,← shift_times,ih d le_rfl,map_sub,convolve,convolve,map_sum]
  apply congrArg (shiftMap hk hh u (T d (times f g)) - ·)
  refine sum_congr rfl fun a ha => ?_
  have hu := HasAntidiagonal.mem_antidiagonal.mp ha
  rw [ih _ (Finsupp.degree_mono (le_self_add.trans_eq hu)),
    ih _ (Finsupp.degree_mono (le_add_self.trans_eq hu)),shift_times]

theorem commute (he : Screen e) (hh : Homogeneous q)
    (ht : Approaches (finiteWeights e h h₀) cubes.box T) (u : Site) (d : ι →₀ ℕ)
    (f : regular hk) :
    T d (shiftMap hk hh (width m • u) f) = shiftMap hk hh u (T d f) := by
  generalize hd : d.degree = n
  induction n using Nat.strong_induction_on generalizing d f with
  | ind n ih =>
    by_cases hz : d = 0
    · rw [hz,ht.start]
      exact Restart.Layer.reverse_shift hh e u f
    have hp : (d.degree:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((Finsupp.degree_eq_zero_iff d).not.mpr hz)
    obtain ⟨G,hG,hg⟩ := graded_sum he hh ht f d
    obtain ⟨F,hF,hf⟩ := graded_sum he hh ht (shiftMap hk hh (width m • u) f) d
    apply smul_right_injective _ hp
    dsimp only
    rw [hf,← map_smul,hg,map_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [map_smul]
    by_cases ha₀ : a.1 = 0
    · rw [ha₀,map_zero,Nat.cast_zero,zero_smul,zero_smul]
    have hp₁ := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff a.1).not.mpr ha₀)
    have he' : a.1.degree + a.2.degree = n := by
      rw [← map_add,HasAntidiagonal.mem_antidiagonal.mp ha,hd]
    refine congrArg ((a.1.degree : ℝ) • ·) (Subtype.ext ?_)
    have hw := (Equiv.addLeft (width m • u)).hasSum_iff.mpr (hF a)
    refine HasSum.unique hw (((translate hh u).hasSum (hG a)).congr_fun ?_)
    intro v
    change (covariance T _ (shiftMap hk hh (width m • u + v) _) _).val = _
    rw [shift_add]
    exact congrArg Subtype.val (transport hh u a.2
      (fun c hc g => ih c.degree (by omega) c g rfl) f (shiftMap hk hh v (h a.1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Translation

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Meet Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Restart.Layer (shiftMap)
open Reference.Action
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type} {h : Action.Series ι (regular hk)}
    {h₀ : Series.term 0 h = 0} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem Predicts.translate (ht : Predicts (weight_box e h h₀) cubes.box T)
    (he : Screen e) (hh : Homogeneous q) (u : Site) (f : regular hk) (d : ι →₀ ℕ) :
    T d (shiftMap hk hh (width m • u) f) = shiftMap hk hh u (T d f) := by
  classical
  exact Translation.commute (h := fun a => Series.term a h) (h₀ := h₀) he hh ht.approaches u d f


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
