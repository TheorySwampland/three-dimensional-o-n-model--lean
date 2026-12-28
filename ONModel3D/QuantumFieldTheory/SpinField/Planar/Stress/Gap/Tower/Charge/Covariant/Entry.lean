module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Covariant.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Stage

/-!
# Signed permutations of a separated stress insertion
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

namespace Cubic

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}

variable {ι : Type} {H : PointSource.Collection ι} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {ρ : P.carrier → ι} {Δ b C : ℝ} {L : ℕ → ℕ+}

open Shell.Visitor (Schedule)


def factor (g : Motion) (i j : Fin 3) : ℝ :=
  (direction (g.2 i) : ℝ) * (direction (g.2 j) : ℝ)

private theorem single (g : Motion) (i j a b : Fin 3) :
    factor g a b * (Matrix.single (g.1 i) (g.1 j) 1 : Tensor) (g.1 a) (g.1 b) =
    factor g i j * (Matrix.single i j 1 : Tensor) a b := by
  rw [Matrix.single_apply,Matrix.single_apply]
  simp only [Equiv.apply_eq_iff_eq]
  split
  · next h => rw [h.1,h.2]
  · simp

theorem pair (g : Motion) (i j : Fin 3) :
    cubeMatrix g.1 g.2 * Insertion.pair (g.1 i,g.1 j) * (cubeMatrix g.1 g.2).transpose =
      factor g i j • Insertion.pair (i,j) := by
  ext a b
  rw [cubeMatrix_conjugate,Matrix.smul_apply,smul_eq_mul]
  change factor g a b * _ = _
  simp only [Insertion.pair,Matrix.add_apply,mul_add,single]
  rw [show factor g j i = factor g i j by unfold factor; ring]

theorem moved (hn : Tendsto n atTop atTop) (hs : Schedule Δ b z (mesh ∘ n) L C)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (g : Motion) (i j : Fin 3) :
    (g.move (Y (τ (g.1 i,g.1 j)))).X = factor g i j • (Y (τ (i,j))).X := by
  change g.act (Y _).X = _
  rw [hτ,hτ]
  funext k σ
  change Shell.Visitor.physical Δ b z (mesh (n k)) (L k) (Insertion.pair (g.1 i,g.1 j))
    (σ ∘ g.index) = factor g i j * Shell.Visitor.physical Δ b z (mesh (n k)) (L k)
      (Insertion.pair (i,j)) σ
  rw [Motion.physical _ _ _ _ _ _ _ (Insertion.pair_symm _), pair,
    Visitor.physical_smul, Pi.smul_apply, smul_eq_mul]

theorem triple_scale {A B D U : PointSource n} {r : ℝ} (h : A.X = r • U.X)
    (k : ℕ) (x : Fin 3 → Site) :
    triple ν A B D k x = r * triple ν U B D k x := by
  simp only [triple,h,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem moved_points (g : Motion) {t : Config 2 3} {ξ : ℕ → Fin 3 → Site}
    (hx : Tendsto (fun k => position (mesh (n k)) ∘ ξ k) atTop (𝓝 t)) :
    Tendsto (fun k => position (mesh (n k)) ∘ (g.index ∘ ξ k)) atTop (𝓝 (g.loc ∘ t)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [Function.comp_apply,g.location]
  exact (g.loc.continuous.tendsto (t i)).comp (tendsto_pi_nhds.mp hx i)

/-- Rotate all three microscopic insertions before passing to the
limit. Projecting the last two labels only changes null sources. -/
theorem entry (R : Readings P) (S : Symmetry P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (hs : Schedule Δ b z (mesh ∘ n) L C)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress R.growing hs (Insertion.pair t)).X)
    (g : Motion) (i j : Fin 3) (x y : P.carrier)
    {t : Config 2 3} (ht : Function.Injective t) :
    factor g i j * H 3 ![τ (i,j), ρ (S.rotate g x), ρ (S.rotate g y)] (g.loc ∘ t) =
      H 3 ![τ (g.1 i,g.1 j),ρ x,ρ y] t := by
  let ξ (k : ℕ) := Stencil.site (mesh (n k)) ∘ t
  have hx : Tendsto (fun k => position (mesh (n k)) ∘ ξ k) atTop (𝓝 t) :=
    Compact.representatives (mesh_vanishing.comp R.growing) t
  let A := Y (τ (g.1 i,g.1 j))
  have hd : A.Degree 3 := by
    unfold A PointSource.Degree
    rw [hτ]
    exact Compact.Active.stress_degree R.growing hs (Insertion.pair_symm _)
  have h₁ := converges hH (i := τ (g.1 i,g.1 j)) (A := A) rfl (hρ x) (hρ y) ht hx
  have h₂ : Tendsto (fun k => triple ν (g.move A)
      (P.source (S.act g x)) (P.source (S.act g y)) k (g.index ∘ ξ k))
      atTop (𝓝 (H 3 ![τ (g.1 i,g.1 j),ρ x,ρ y] t)) := by
    refine h₁.congr fun k => ?_
    refine (rotated P.free g A (P.source x) (P.source y) k (ξ k)).symm.trans ?_
    simp only [triple,S.value,Motion.move]
  have ht' : Function.Injective (g.loc ∘ t) := g.loc.injective.comp ht
  have hp := project R (g.degree hd) (S.act g x) (S.act g y) ht' (moved_points g hx) h₂
  have h₃ := converges hH (i := τ (i,j)) (A := Y (τ (i,j))) rfl
    (hρ (S.rotate g x)) (hρ (S.rotate g y)) ht' (moved_points g hx)
  refine tendsto_nhds_unique ((h₃.const_mul (factor g i j)).congr fun k => ?_) hp
  exact (triple_scale (moved R.growing hs hτ g i j) k (g.index ∘ ξ k)).symm

end Cubic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
