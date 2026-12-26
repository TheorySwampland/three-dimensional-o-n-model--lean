module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Derivative

/-! The Gaussian record remains independent of the empty axis. Its
coefficients in the second variation have the same property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique

variable {V T : Type} {N : ℕ+} {b c : Fin N} {g : (V → SpinSpace N) → ℝ}

theorem smooth_test [Fintype V] (hs : ContDiff ℝ 1 g) (ℓ : T → V) (c : Fin N) (S : Finset T)
    (x : S → ℝ) : ContDiff ℝ 1 (test g ℓ c S x) := by
  have he : ContDiff ℝ 1 fun y : V → SpinSpace N => Weak.exponent S (fun i => y (ℓ i) c) x := by
    unfold Weak.exponent
    refine ContDiff.sum fun i _ => ?_
    exact
      contDiff_const.mul ((contDiff_const.sub (Pair.smooth (ℓ i) c)).pow 2)
  unfold test
  simp only [Weak.phi_exp]
  exact hs.mul (contDiff_const.mul he.exp)

theorem flat_observation [DecidableEq V] (hbc : b ≠ c) (ℓ : T → V) (F : (T → ℝ) → ℝ) :
    Pair.Flat b (fun y : V → SpinSpace N => F fun i => y (ℓ i) c) := by
  refine Pair.flat_of_eq fun k y t => congrArg F (funext fun i => ?_)
  by_cases he : ℓ i = k
  · simp [he,hbc.symm]
  rw [Function.update_of_ne he]

theorem flat_test [DecidableEq V] (hf : Pair.Flat b g) (hbc : b ≠ c) (ℓ : T → V)
    (S : Finset T) (x : S → ℝ) : Pair.Flat b (test g ℓ c S x) :=
  hf.mul (flat_observation hbc ℓ (fun Y => Noise.phi S Y x))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique
end
