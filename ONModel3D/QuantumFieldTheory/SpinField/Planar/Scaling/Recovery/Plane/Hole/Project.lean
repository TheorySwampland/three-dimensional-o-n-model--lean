module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Support

/-! The single-hole projection acts on the hole and its controlling
angles, and leaves the other angle labels fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project

open Matrix Finset UniqueCFT.Entropy Scaling.Equator.Loop.Time.Light.Wave

variable {α : Type} [DecidableEq α]

def entries (D Y : Finset α) (u : Pattern D → ℝ) : Matrix (Pattern D) (Pattern D) ℂ :=
  fiberMatrix (rest Y) u

theorem entries_apply (D Y : Finset α) (u : Pattern D → ℝ) (p q : Pattern D) :
    entries D Y u p q = if rest Y p = rest Y q then ((u p * u q : ℝ) : ℂ) else 0 :=
  rfl

def T (D Y : Finset α) (u : Pattern D → ℝ) :
    EuclideanSpace ℂ (Pattern D) →L[ℂ] EuclideanSpace ℂ (Pattern D) :=
  toEuclideanCLM (𝕜 := ℂ) (n := Pattern D) (entries D Y u)

def Normalized (D Y : Finset α) (u : Pattern D → ℝ) : Prop :=
  FiberNormalized (rest Y) u

theorem T_star (D Y : Finset α) (u : Pattern D → ℝ) : star (T D Y u) = T D Y u :=
  fiberOperator_star (rest Y) u

variable {D Y Z : Finset α} {u : Pattern D → ℝ}

theorem T_mul_self (hu : Normalized D Y u) : T D Y u * T D Y u = T D Y u :=
  fiberOperator_mul_self hu

theorem T_norm_le_one (hu : Normalized D Y u) : ‖T D Y u‖ ≤ 1 :=
  fiberOperator_norm_le_one hu

theorem T_isStarProjection (hu : Normalized D Y u) : IsStarProjection (T D Y u) :=
  ⟨T_mul_self hu, T_star D Y u⟩

/-- Hold the buffer coordinates fixed and project along the hole. -/
def control (Y Z : Finset α) (v : Pattern (Y ∪ Z) → ℝ) :
    Matrix (Pattern (Y ∪ Z)) (Pattern (Y ∪ Z)) ℂ :=
  fiberMatrix (restrictBits subset_union_right) v

theorem T_onRegion (hy : Y ⊆ D) (hz : Z ⊆ D) (hd : Disjoint Y Z)
    (v : Pattern (Y ∪ Z) → ℝ)
    (hu : ∀ p, u p = v (restrictBits (union_subset hy hz) p)) :
    T D Y u = onRegion (union_subset hy hz) (control Y Z v) := by
  rw [T, onRegion]
  congr 1
  ext p q
  have he := rest_iff hd hz rfl p q
  have hr (r : Pattern D) :
      restrictBits (subset_union_right : Z ⊆ Y ∪ Z) (restrictBits (union_subset hy hz) r) =
        restrictBits hz r := rfl
  simp only [entries_apply, of_apply, control, fiberMatrix, Matrix.one_apply, hu, he, hr]
  split_ifs <;> simp_all

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project
end
