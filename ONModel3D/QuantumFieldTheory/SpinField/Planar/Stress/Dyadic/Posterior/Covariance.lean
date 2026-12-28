module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Match

/-! Lattice translation and inversion of a rooted, noise-averaged affine chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory

variable {I J : Type} [Fintype I] [Fintype J] {ν : Law}
    {T : Table I} {U : Table J} {f : I ≃ J}
    {τ : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2} {a : Axis → ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

omit [Fintype I] [Fintype J] in
theorem matches_shift (u : Site) (f : I ≃ J)
    (hr : U.root = f T.root) (hp : ∀ i, U.pos (f i) = T.pos i)
    (hs : ∀ i j σ, U.signal (f i, j) (moveSpin u σ) = T.signal (i, j) σ)
    (hv : ∀ i b j σ, U.velocity (f i) b j (moveSpin u σ) = T.velocity i b j σ) :
    Matches T U f (shift u) (fun _ => 1) where
  root := hr
  distance i j := by rw [hp, hp]
  signal := hs
  velocity i b j σ := (hv i b j σ).trans (one_mul _).symm
  unit _ := one_mul _
  weight n A i b := by
    have he : U.pos ∘ (f ∘ i) = T.pos ∘ i := funext fun k => hp (i k)
    rw [he, Finset.prod_const_one, one_mul]

omit [Fintype I] [Fintype J] in
theorem matches_reflect (f : I ≃ J)
    (hr : U.root = f T.root) (hp : ∀ i, U.pos (f i) = -T.pos i)
    (hs : ∀ i j σ, U.signal (f i, j) (σ ∘ Neg.neg) = T.signal (i, j) σ)
    (hv : ∀ i b j σ, U.velocity (f i) b j (σ ∘ Neg.neg) = parity b * T.velocity i b j σ) :
    Matches T U f reflect parity where
  root := hr
  distance i j := by
    rw [hp, hp, neg_sub_neg, ← neg_sub]
    exact Geometry.radius_neg _
  signal := hs
  velocity := hv
  unit := parity_sq
  weight n A i b := by
    have he : U.pos ∘ (f ∘ i) = fun k => -(T.pos ∘ i) k := funext fun k => hp (i k)
    rw [he]
    exact weight_reflect _ _ _ _

theorem root_translate (hν : IsFreeBoundaryState betaChi ν) (u : Site) (f : I ≃ J)
    (hr : U.root = f T.root) (hp : ∀ i, U.pos (f i) = T.pos i)
    (hs : ∀ i j σ, U.signal (f i, j) (moveSpin u σ) = T.signal (i, j) σ)
    (hv : ∀ i b j σ, U.velocity (f i) b j (moveSpin u σ) = T.velocity i b j σ)
    (M : ℝ) (p : Part) (σ : SpinConfiguration 2) :
    root ν M p U (moveSpin u σ) = root ν M p T σ :=
  (matches_shift u f hr hp hs hv).root_eq (shift_preserving hν u) M p σ

theorem root_reflect (hν : IsFreeBoundaryState betaChi ν) (f : I ≃ J)
    (hr : U.root = f T.root) (hp : ∀ i, U.pos (f i) = -T.pos i)
    (hs : ∀ i j σ, U.signal (f i, j) (σ ∘ Neg.neg) = T.signal (i, j) σ)
    (hv : ∀ i b j σ, U.velocity (f i) b j (σ ∘ Neg.neg) = parity b * T.velocity i b j σ)
    (M : ℝ) (p : Part) (σ : SpinConfiguration 2) :
    root ν M p U (σ ∘ Neg.neg) = root ν M p T σ :=
  (matches_reflect f hr hp hs hv).root_eq (reflect_preserving hν) M p σ

theorem centered_translate (hν : IsFreeBoundaryState betaChi ν) (u : Site) (f : I ≃ J)
    (hr : U.root = f T.root) (hp : ∀ i, U.pos (f i) = T.pos i)
    (hs : ∀ i j σ, U.signal (f i, j) (moveSpin u σ) = T.signal (i, j) σ)
    (hv : ∀ i b j σ, U.velocity (f i) b j (moveSpin u σ) = T.velocity i b j σ)
    (M : ℝ) (p : Part) (σ : SpinConfiguration 2) :
    centered ν (root ν M p U) (moveSpin u σ) = centered ν (root ν M p T) σ :=
  (matches_shift u f hr hp hs hv).centered_eq (shift_preserving hν u) M p σ

theorem centered_reflect (hν : IsFreeBoundaryState betaChi ν) (f : I ≃ J)
    (hr : U.root = f T.root) (hp : ∀ i, U.pos (f i) = -T.pos i)
    (hs : ∀ i j σ, U.signal (f i, j) (σ ∘ Neg.neg) = T.signal (i, j) σ)
    (hv : ∀ i b j σ, U.velocity (f i) b j (σ ∘ Neg.neg) = parity b * T.velocity i b j σ)
    (M : ℝ) (p : Part) (σ : SpinConfiguration 2) :
    centered ν (root ν M p U) (σ ∘ Neg.neg) = centered ν (root ν M p T) σ :=
  (matches_reflect f hr hp hs hv).centered_eq (reflect_preserving hν) M p σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
