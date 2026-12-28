module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Product

/-! # The original six faces have all the required margins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

def label : Panel Unit 0 ≃ Fin 3 × Bool where
  toFun := fun t => (t.2.1.val, t.2.2)
  invFun := fun p => ((), ⟨p.1, Nat.zero_le _⟩, p.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def initial (k w : ℕ) : Family (Panel Unit 0) :=
  ⟨fun t => face k w t.2.1.val t.2.2, fun t => faceSites k w t.2.1.val t.2.2⟩

theorem initial_shape {w : ℕ} (a : Scale n k m) (hl : 4*m ≤ w) (hu : w ≤ n) :
    Shape (initial k w) 5 n k m := by
  have h1 := a.inner
  have h2 := a.narrow
  have h3 := a.wide
  have hw := face_separated (show w ≤ 8*k by omega)
  constructor
  · refine ⟨fun _ _ he => face_endpoints _ he,
      fun _ => face_subset (by omega : 0 < n) a.outer _ _ _,
      fun _ => face_flat _ _ _ _, ?_⟩
    intro i j hne x hx y hy
    exact le_trans (Nat.cast_le.mpr (show m ≤ w by omega)) (hw (label.injective.ne hne) x hx y hy)
  · exact fun _ _ _ hx => face_pos hx
  · exact fun _ _ _ hx => face_neg hx
  · intro t x hx j _ hj
    have hu' := face_earlier (i := t.2.1.val) (pos := t.2.2)
      (k := k) (m := w) (x := x) hx hj
    omega

theorem partialMean_le_initial (hν : IsFreeBoundaryState betaChi ν) (hf : Test n f) (k w : ℕ) :
    partialMean ν k w f ≤ (initial k w).mean ν f := by
  have he (σ : SpinConfiguration 2) :
      (initial k w).value ν σ =
        ∏ p : Fin 3 × Bool, Door.factor ν (face k w p.1 p.2) σ :=
    Fintype.prod_equiv label (fun t => Door.factor ν ((initial k w).bonds t) σ)
      (fun p => Door.factor ν (face k w p.1 p.2) σ) fun _ => rfl
  simp only [Family.mean, he]
  exact partialMean_le hν hf k w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
