module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Single
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Damp

/-! The record at zero tilt and the linear and quadratic terms obtained
by replacing the observed coordinate by an oblique projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique

variable {V T : Type} {N : ℕ+}

def test (g : (V → SpinSpace N) → ℝ) (ℓ : T → V) (c : Fin N) (S : Finset T)
    (x : S → ℝ) (y : V → SpinSpace N) : ℝ :=
  g y * Noise.phi S (fun i => y (ℓ i) c) x

def D (ℓ : T → V) (b c : Fin N) (S : Finset T) (x d v : S → ℝ) (y : V → SpinSpace N) : ℝ :=
  ∑ i : S, ((x i - y (ℓ i) c) * v i - d i) * y (ℓ i) b

def R (ℓ : T → V) (b : Fin N) (S : Finset T) (v : S → ℝ) (y : V → SpinSpace N) : ℝ :=
  ∑ i : S, v i ^ 2 * y (ℓ i) b ^ 2

variable (ℓ : T → V) (b c : Fin N) (S : Finset T) (x d v : S → ℝ)

theorem continuous_test {g : (V → SpinSpace N) → ℝ} (hg : Continuous g) :
    Continuous (test g ℓ c S x) := by
  have hp : Continuous (fun y : V → SpinSpace N => fun i => y (ℓ i) c) := by fun_prop
  have hm : Continuous (fun y : V → SpinSpace N => ((fun i => y (ℓ i) c), x)) :=
    hp.prodMk continuous_const
  exact hg.mul ((Noise.continuous_phi S).comp hm)

theorem continuous_D : Continuous (D ℓ b c S x d v) := by
  unfold D
  fun_prop

theorem continuous_R : Continuous (R ℓ b S v) := by
  unfold R
  fun_prop

theorem R_nonneg (y : V → SpinSpace N) : 0 ≤ R ℓ b S v y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique
end
