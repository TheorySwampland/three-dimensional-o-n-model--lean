module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-!
# Signed color symmetry at separated points

Independent unit bumps read the magnetic kernel. The signed permutation
law survives that limit, then passes to all mixed words by point splitting.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology

open Scaling.Collision.Split (bump bump_at)

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {n : ℕ}

theorem Color.kernel (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (e : Equiv.Perm (Fin 2)) (s : Fin 2 → Bool)
    (l : Fin n → Fin 2) (x : Config 2 n) (hx : Function.Injective x) :
    K n l x = (∏ i, Color.coeff s (l i)) * K n (e ∘ l) x := by
  have ht (u : Fin n → Fin 2) := Scaling.FirstZero.Ball.word_limit hm hk u hx
    (F := fun j i => bump (x i) j) Rotation.radius_tendsto (fun j i => bump_at (x i) j)
  exact tendsto_nhds_unique (ht l) (((ht (e ∘ l)).const_mul _).congr fun j =>
    (Color.moment ho e s l (fun i => bump (x i) j)).symm)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {T : Insertion}

theorem IsConformalStressTensor.color (h : IsConformalStressTensor μ K Δ B G T)
    (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (e : Equiv.Perm (Fin 2)) (s : Fin 2 → Bool) (l : Fin n → Fin 2 ⊕ Tensor)
    (x : Config 2 n) (hx : Function.Injective x) :
    G n l x = Splitting.character (Color.coeff s) l * G n (Splitting.relabel e ∘ l) x := by
  refine Splitting.transport h.conformal h.splitting h.conformal h.splitting
    e (Color.coeff s) (Color.coeff_sq s) ?_ n l x hx
  intro m u y hy
  rw [h.magnetization m u y hy, h.magnetization m (e ∘ u) y hy]
  exact Color.kernel ho hm hk e s u y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
