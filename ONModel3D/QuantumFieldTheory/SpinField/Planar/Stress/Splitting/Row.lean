module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular

/-! # A fixed physical half-width in a mixed XY word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Stencil
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {D : Calibration} {n : ℕ}

/-- A single reading at integer width R and physical radius √2 t. -/
def trial (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) (t : Spacing) (A : Tensor) (c : Part) (x : Point 2)
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (R : ℕ+) : ℝ :=
  let a := ratioMesh t R
  word ν Δ B z D a 0
    (Fin.cons (.tensor (component A c) (fun _ => .growing (fun _ => R))) (referenceSlot ∘ l))
    (Fin.cons (site a x) (site a ∘ y))

def pairSites (t : Spacing) (x : Point 2) (y : Config 2 n) (j : Fin 3) (s : Bool)
    (R : ℕ+) : Fin (n+2) → Site :=
  let a := ratioMesh t R
  let v := offset R.val j s
  Fin.cons (site a x + v) (Fin.cons (site a x - v) (site a ∘ y))

variable {t : Spacing} {x : Point 2} {y : Config 2 n}

theorem tendsto_pairSites (t : Spacing) (x : Point 2) (y : Config 2 n) (j : Fin 3) (s : Bool) :
    let u := (Real.sqrt 2 * t.val) • faceDirection j s
    Tendsto (fun R => position (ratioMesh t R) ∘ pairSites t x y j s R)
      atTop (𝓝 (Fin.cons (x+u) (Fin.cons (x-u) y) : Config 2 (n+2))) := by
  let u := (Real.sqrt 2 * t.val) • faceDirection j s
  have hx := tendsto_site (ratioMesh_vanishing t) (tendsto_const_nhds (x := x))
  have hy := tendsto_config (ratioMesh_vanishing t) (tendsto_const_nhds (x := y))
  refine (tendsto_cons (hx.add_const u) (tendsto_cons (hx.sub_const u) hy)).congr fun R => ?_
  simp only [pairSites, position_cons, position_add_offset, position_sub_offset,
    mul_assoc (Real.sqrt 2), mesh_mul, u]

theorem reindex_reference (φ : ℕ → ℕ) (l : Fin n → Fin 2 ⊕ Tensor) :
    reindexSlot φ ∘ (referenceSlot ∘ l) = referenceSlot ∘ l := by
  funext i
  simp only [Function.comp_apply]
  cases l i <;> rfl

theorem reference_word_time (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
    (l : Fin n → Fin 2 ⊕ Tensor) (k j : ℕ) :
    word ν Δ B z D b k (referenceSlot ∘ l) = word ν Δ B z D b j (referenceSlot ∘ l) := by
  have he := word_reindexSlot (ν := ν) (Δ := Δ) (B := B) (z := z) (D := D)
    (fun _ => j) k b (referenceSlot ∘ l)
  rw [reindex_reference] at he
  exact he

theorem reference_pair_limit (h : BasicValue ν Δ B z D (correlations G))
    (l : Fin n → Fin 2 ⊕ Tensor) (hd : Distinct t x y)
    (j : Fin 3) (s : Bool) (i : Fin 2) :
    let u := (Real.sqrt 2 * t.val) • faceDirection j s
    Tendsto (fun R => word ν Δ B z D (ratioMesh t R) 0
      (Fin.cons (.spin i) (Fin.cons (.spin i) (referenceSlot ∘ l))) (pairSites t x y j s R))
      atTop (𝓝 (referenceKernel ν Δ B z D (n+2) (Fin.cons (.inl i) (Fin.cons (.inl i) l))
        (Fin.cons (x+u) (Fin.cons (x-u) y)))) := by
  let m : Fin (n+2) → Fin 2 ⊕ Tensor := Fin.cons (.inl i) (Fin.cons (.inl i) l)
  refine tendsto_iff_seq_tendsto.mpr fun R hR => ?_
  have ha : Vanishing (ratioMesh t ∘ R) := (ratioMesh_vanishing t).comp hR
  have ht := h.at_slots ha m (referenceSlot ∘ m)
    (fun _ => allowed_referenceSlot _ _ _) (fun _ => basicWidth_referenceSlot _)
    (fun _ => rfl) (fun _ => coefficient_referenceSlot _ _)
    (pairSites t x y j s ∘ R) (hd j s) ((tendsto_pairSites t x y j s).comp hR)
  apply ht.congr
  intro k
  rw [reference_word_time ν Δ B z D _ m k 0]
  dsimp only [Function.comp_apply, m]
  rw [Fin.comp_cons, Fin.comp_cons]
  rfl

/-- The growing reading at a fixed physical width agrees in the limit
with the split kernel, including when the spectators contain tensors. -/
theorem row_limit (hv : BasicValue ν Δ B z D (correlations G))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (A : Tensor) (c : Part) (l : Fin n → Fin 2 ⊕ Tensor) (hd : Distinct t x y) :
    Tendsto (trial ν Δ B z D t A c x l y) atTop
      (𝓝 (splitStress (referenceKernel ν Δ B z D) Δ B (Real.sqrt 2 * t.val)
        (component A c) x l y)) := by
  have hr := tendsto_splitRatio hν hS h hD c t
  have hl := hr.mul ((tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun s _ =>
        (tendsto_finsetSum Finset.univ fun i _ =>
          reference_pair_limit hv l hd j s i).const_mul (weight (component A c) j s)).const_mul
      (-(3 * Δ) / (8 * Real.pi * B) *
        ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2)))
  rw [one_mul] at hl
  apply hl.congr
  intro R
  exact (word_growing_component ν Δ B z D t (fun _ => R) 0 A c l
    (site (ratioMesh t R) x) (site (ratioMesh t R) ∘ y)).symm

end Stencil

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
