module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Block
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! Compare a fixed number of coefficients before selecting a visit. A moving row with invertible first coefficient cancels at every one of those degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align

open Filter Finset Module Meet.Posterior Selection.Path Selection.Path.Series
open scoped Topology Ring Classical

variable {X Y E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {l : Filter ℕ}

def Through (k : ℕ) (P Q : FormalMultilinearSeries ℝ X E) : Prop :=
  ∀ n ≤ k, P n = Q n

theorem Through.refl (k : ℕ) (P : FormalMultilinearSeries ℝ X E) : Through k P P :=
  fun _ _ => rfl

variable {P Q R : FormalMultilinearSeries ℝ X E}

theorem Through.symm (hp : Through k P Q) : Through k Q P :=
  fun n hn => (hp n hn).symm

theorem Through.trans (hp : Through k P Q) (hq : Through k Q R) : Through k P R :=
  fun n hn => (hp n hn).trans (hq n hn)

theorem Through.comp {T U : FormalMultilinearSeries ℝ E F}
    (ht : Through k T U) (hp : Through k P Q) : Through k (T.comp P) (U.comp Q) :=
  fun _ hn => composition_eq (fun i hi => ht i (hi.trans hn)) (fun i hi => hp i (hi.trans hn))

theorem Through.derivative (hp : Through (k+1) P Q) :
    Through k P.derivSeries Q.derivSeries :=
  fun i hi => derivative_eq (hp (i+1) (Nat.succ_le_succ hi))

theorem Through.id {P : FormalMultilinearSeries ℝ X E} (hP : P 0 = 0) :
    (FormalMultilinearSeries.id ℝ E 0).comp P = P :=
  FormalMultilinearSeries.id_comp' P _ 0 (by rw [hP]; rfl)

theorem cancel [FiniteDimensional ℝ E] (T : FormalMultilinearSeries ℝ E E)
    (ht : IsUnit (first T)) (hP : P 0 = 0) (hQ : Q 0 = 0)
    (h : Through k (T.comp P) (T.comp Q)) :
    Through k P Q := by
  have hi : Function.Injective (first T).toLinearMap := by
    intro x y e
    change first T x = first T y at e
    have he := congrArg (fun z : E => (Ring.inverse (first T)) z) e
    change ((first T)⁻¹ʳ * first T) x = ((first T)⁻¹ʳ * first T) y at he
    rw [Ring.inverse_mul_cancel _ ht] at he
    exact he
  let B := ((first T).toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  have hb : T 1 = (continuousMultilinearCurryFin1 ℝ E E).symm B :=
    ((continuousMultilinearCurryFin1 ℝ E E).symm_apply_apply _).symm
  have hs := (Through.refl k (T.leftInv B 0)).comp h
  rw [← FormalMultilinearSeries.comp_assoc,← FormalMultilinearSeries.comp_assoc,
    FormalMultilinearSeries.leftInv_comp T B 0 hb,Through.id hP,Through.id hQ] at hs
  exact hs

theorem eventual_through [FiniteDimensional ℝ X] {P Q : Family ℕ X E}
    (h : ∀ n v, ∀ᶠ s in l, P s n v = Q s n v) (k : ℕ) :
    ∀ᶠ s in l, Through k (P s) (Q s) := by
  let b := finBasis ℝ X
  have e (n) : ∀ᶠ s in l, P s n = Q s n := by
    have ha := eventually_all.mpr
      (fun v : Fin n → Fin (finrank ℝ X) => h n (fun i => b (v i)))
    filter_upwards [ha] with s hs
    exact ContinuousMultilinearMap.toMultilinearMap_injective
      (Module.Basis.ext_multilinear (fun _ => b) hs)
  filter_upwards [(eventually_all_finset (range (k+1))).mpr (fun n _ => e n)] with s hs n hn
  exact hs n (mem_range.mpr (Nat.lt_succ_of_le hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align
end
