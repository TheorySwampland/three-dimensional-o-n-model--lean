module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.MomentSphere

/-! The quartic and sextic invariants integrated against a radial weight, the
spherical means 1/5 and 1/105 used in summable/laplacian.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation

variable {g : ℝ → ℝ}

theorem combination_integrable (hg : Continuous g) (hs : HasCompactSupport g) {m : ℕ}
    (w : Fin m → ℝ) (e : Fin m → Fin 3 → ℕ) :
    Integrable fun x : Point 2 => ∑ n, w n *
      (x 0^e n 0 * x 1^e n 1 * x 2^e n 2 * g (∑ i, x i^2)) :=
  integrable_finsetSum _ fun _ _ => (radial_integrable hg hs _ _ _).const_mul _

theorem combination (hg : Continuous g) (hs : HasCompactSupport g) {m : ℕ}
    (w : Fin m → ℝ) (e : Fin m → Fin 3 → ℕ) :
    ∫ x : Point 2, ∑ n, w n * (x 0^e n 0 * x 1^e n 1 * x 2^e n 2 * g (∑ i, x i^2)) =
      ∑ n, w n * radial g (e n 0) (e n 1) (e n 2) := by
  rw [integral_finsetSum _ fun _ _ => (radial_integrable hg hs _ _ _).const_mul _]
  simp only [integral_const_mul,radial]

theorem pairs_eq (x : Point 2) : pairs x * g (∑ i, x i^2) =
    ∑ n : Fin 3, (![1,1,1] : Fin 3 → ℝ) n * (x 0^(![![2,2,0],![0,2,2],![2,0,2]] n 0) *
      x 1^(![![2,2,0],![0,2,2],![2,0,2]] n 1) * x 2^(![![2,2,0],![0,2,2],![2,0,2]] n 2) *
        g (∑ i, x i^2)) := by
  simp [Fin.sum_univ_succ,pairs]
  ring

theorem pairs_integrable (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable fun x : Point 2 => pairs x * g (∑ i, x i^2) := by
  simp only [pairs_eq]
  exact combination_integrable hg hs _ _

theorem triple_integrable (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable fun x : Point 2 => triple x * g (∑ i, x i^2) :=
  radial_integrable hg hs 2 2 2

theorem pairs_mean (hg : Continuous g) (hs : HasCompactSupport g) :
    ∫ x : Point 2, pairs x * g (∑ i, x i^2) =
      1/5 * ∫ x : Point 2, (∑ i, x i^2)^2 * g (∑ i, x i^2) := by
  have h1 : ∫ x : Point 2, pairs x * g (∑ i, x i^2) =
      radial g 2 2 0 + radial g 0 2 2 + radial g 2 0 2 := by
    simp only [pairs_eq]
    rw [combination hg hs]
    simp [Fin.sum_univ_succ]
    ring
  have h2 : ∫ x : Point 2, (∑ i, x i^2)^2 * g (∑ i, x i^2) =
      radial g 4 0 0 + radial g 0 4 0 + radial g 0 0 4 +
        2 * (radial g 2 2 0 + radial g 0 2 2 + radial g 2 0 2) := by
    trans ∑ n : Fin 6, (![1,1,1,2,2,2] : Fin 6 → ℝ) n *
      radial g (![![4,0,0],![0,4,0],![0,0,4],![2,2,0],![0,2,2],![2,0,2]] n 0)
        (![![4,0,0],![0,4,0],![0,0,4],![2,2,0],![0,2,2],![2,0,2]] n 1)
        (![![4,0,0],![0,4,0],![0,0,4],![2,2,0],![0,2,2],![2,0,2]] n 2)
    · rw [← combination hg hs]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [Fin.sum_univ_succ]
      ring
    · simp [Fin.sum_univ_succ]
      ring
  have h3 := radial_turn hg hs 0
  rw [h1,h2]
  linarith [radial_swap (g := g) 4 0 0,radial_cycle (g := g) 0 4 0,radial_cycle (g := g) 2 2 0,
    radial_cycle (g := g) 0 2 2]

theorem triple_mean (hg : Continuous g) (hs : HasCompactSupport g) :
    ∫ x : Point 2, triple x * g (∑ i, x i^2) =
      1/105 * ∫ x : Point 2, (∑ i, x i^2)^3 * g (∑ i, x i^2) := by
  have h1 : ∫ x : Point 2, triple x * g (∑ i, x i^2) = radial g 2 2 2 := rfl
  let e : Fin 10 → Fin 3 → ℕ := ![![6,0,0],![0,6,0],![0,0,6],![4,2,0],![2,4,0],![0,4,2],![0,2,4],
    ![2,0,4],![4,0,2],![2,2,2]]
  have h2 : ∫ x : Point 2, (∑ i, x i^2)^3 * g (∑ i, x i^2) =
      radial g 6 0 0 + radial g 0 6 0 + radial g 0 0 6 +
        3 * (radial g 4 2 0 + radial g 2 4 0 + radial g 0 4 2 + radial g 0 2 4 +
          radial g 2 0 4 + radial g 4 0 2) + 6 * radial g 2 2 2 := by
    trans ∑ n : Fin 10, (![1,1,1,3,3,3,3,3,3,6] : Fin 10 → ℝ) n *
      radial g (e n 0) (e n 1) (e n 2)
    · rw [← combination hg hs]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [e,Fin.sum_univ_succ]
      ring
    · simp [e,Fin.sum_univ_succ]
      ring
  have h3 := radial_turn hg hs 2
  have h4 := radial_turn_six hg hs
  rw [h1,h2]
  linarith [radial_swap (g := g) 6 0 0,radial_cycle (g := g) 0 6 0,radial_cycle (g := g) 4 2 0,
    radial_cycle (g := g) 0 4 2,radial_cycle (g := g) 2 4 0,radial_cycle (g := g) 0 2 4,
    radial_swap (g := g) 4 2 0]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
