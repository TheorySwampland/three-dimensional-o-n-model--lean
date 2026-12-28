module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Weight

/-! An invisible stationary signed response is zero, since the
original letter cylinders are total for the spatial input norm.
Consequently it suffices to test the first feedback on the potential
modes. No stationary posterior response has to be computed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Prediction

open Reference Coupling

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E H V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Tests A E} {q : Letters A}
    {Q : Sample B q} {L : Exhaustion} {w : ℕ → ℝ}
    (P : Prediction Q H) {I : X →L[ℝ] V} {G : V →L[ℝ] P.Test →L[ℝ] ℝ}

theorem total (h : Q.LayerNorm L w) {d : P.Test →L[ℝ] ℝ}
    (hd : ∀ S x, d (P.tests.word S x) = 0) : d = 0 := by
  have he : d.comp P.lift = 0 := h.ext hd
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨f,rfl⟩ := P.surjective t
  exact DFunLike.congr_fun he f

/-- Failure of visibility is precisely a kernel in the one-step
feedback on the center subspace. -/
theorem visible_iff (h : Q.LayerNorm L w) :
    (∀ x (d : P.Test →L[ℝ] ℝ), d P.tests.one = 0 → d = G (I x) + P.posterior d →
      (∀ S z, d (P.tests.word S z) = 0) → x = 0) ↔
      Function.Injective (G.comp I) := by
  constructor
  · intro hz x y he
    apply sub_eq_zero.mp
    refine hz (x-y) 0 rfl ?_ (fun _ _ => rfl)
    rw [map_zero,add_zero,map_sub,map_sub]
    exact (sub_eq_zero.mpr (show G (I x) = G (I y) from he)).symm
  intro hi x d _ he hd
  rw [P.total h hd,map_zero,add_zero] at he
  exact hi (he.symm.trans ((G.comp I).map_zero.symm))

/-- An actual finite-box detector calibrated on every stationary
solution, with the mass constraint only on the signed response. -/
theorem detector [FiniteDimensional ℝ X] (h : Q.LayerNorm L w)
    (hG : ∀ x, G x P.tests.one = 0) (hi : Function.Injective (G.comp I)) :
    ∃ D : Detector A X, Separates I G (P.posterior.comp (remove P.tests.mass P.average))
      (P.tests.cylinders.operator D) ∧
      ∀ x (d : P.Test →L[ℝ] ℝ), d P.tests.one = 0 → d = G (I x) + P.posterior d →
        D.eval (P.tests.cylinders.table d) = x := by
  have hv := (P.visible_iff (I := I) (G := G) h).mpr hi
  have ht (x : X) (d : P.Test →L[ℝ] ℝ)
      (he : d = G (I x) + P.posterior.comp (remove P.tests.mass P.average) d)
      (hd : ∀ S, P.tests.cylinders.read S d = 0) : x = 0 := by
    have hz : P.tests.mass d = 0 := by
      conv_lhs => rw [he]
      rw [map_add,ContinuousLinearMap.comp_apply]
      have hr : P.tests.mass (P.posterior (remove P.tests.mass P.average d)) = 0 :=
        (P.preserve (remove P.tests.mass P.average d)).trans
          (remove_zero (m := P.tests.mass) (u := P.average) P.average_one d)
      rw [hr,add_zero]
      exact hG (I x)
    rw [ContinuousLinearMap.comp_apply,remove_eq hz] at he
    exact hv x d hz he fun S z => congrFun (hd S) z
  have hc : ‖P.posterior.comp (remove P.tests.mass P.average)‖ < 1 := P.contraction
  obtain ⟨D,hD,hread⟩ := P.tests.cylinders.stationary hc ht
  refine ⟨D,hD,fun x d hz he => hread x d ?_⟩
  rw [ContinuousLinearMap.comp_apply,remove_eq (show P.tests.mass d = 0 from hz)]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Prediction
