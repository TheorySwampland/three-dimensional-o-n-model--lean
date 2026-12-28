module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Trial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change

/-!
# The split limit with a tensor word of spectators

Only the limits with two extra magnetic legs are used here. The chosen mesh
need not be related exactly to the limiting physical separation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Reconstruction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B ε C H : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {D : Calibration} {n : ℕ}
    {a : ℕ → Spacing}

variable {R : ℕ → ℕ+} {t : ℝ} {l : Fin n → Fin 2 ⊕ Tensor}
    {x : ℕ → Site} {y : ℕ → Fin n → Site} {p : Point 2} {q : Config 2 n}

private theorem pair_limit
    (ih : ∀ i : Fin 2, Reads ν Δ B z D G (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (ha : Vanishing a) (ht : 0 < t)
    (hu : Tendsto (fun k => (a k).val * ((R k).val : ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun k => position (a k) (x k)) atTop (𝓝 p))
    (hy : Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 q))
    (hd : Stencil.Distinct ⟨t, ht⟩ p q) (j : Fin 3) (s : Bool) (i : Fin 2) :
    let u := (Real.sqrt 2 * t) • faceDirection j s
    Tendsto (fun k =>
      let v := offset (R k).val j s
      word ν Δ B z D (a k) k
        (Fin.cons (.spin i) (Fin.cons (.spin i) (referenceSlot ∘ l)))
        (Fin.cons (x k + v) (Fin.cons (x k - v) (y k)))) atTop
      (𝓝 (G (n + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) l))
        (Fin.cons (p + u) (Fin.cons (p - u) q)))) := by
  let v := fun k => offset (R k).val j s
  have hv := (hu.const_mul (Real.sqrt 2)).smul_const (faceDirection j s)
  have hw := ih i ha (fun k => Fin.cons (x k + v k) (Fin.cons (x k - v k) (y k))) _ (hd j s)
  simp only [v, position_add_offset, position_sub_offset,
    mul_assoc (Real.sqrt 2), Fin.comp_cons] at hw
  exact hw (Stencil.tendsto_cons (hx.add hv) (Stencil.tendsto_cons (hx.sub hv) hy))

private theorem row_component
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (ih : ∀ i : Fin 2, Reads ν Δ B z D G (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (ha : Vanishing a) (hR : Tendsto R atTop atTop) (ht : 0 < t)
    (hu : Tendsto (fun k => (a k).val * ((R k).val : ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun k => position (a k) (x k)) atTop (𝓝 p))
    (hy : Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 q))
    (hd : Stencil.Distinct ⟨t, ht⟩ p q) (A : Tensor) (c : Part) :
    Tendsto (fun k => word ν Δ B z D (a k) k (growSlot (component A c) R l)
      (Fin.cons (x k) (y k))) atTop
      (𝓝 (splitStress G Δ B (Real.sqrt 2 * t) (component A c) p l q)) := by
  have he := tendsto_splitRatio_moving hν hS h hD c (u := fun k => Gap.spread (a k) (R k))
    hR ht hu
  have hs := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_finsetSum Finset.univ fun s _ =>
      (tendsto_finsetSum Finset.univ fun i _ =>
        pair_limit ih ha ht hu hx hy hd j s i).const_mul (weight (component A c) j s)
  have hh := ((hu.const_mul (Real.sqrt 2)).const_mul 2).rpow_const
    (p := 2 * Δ - 3) (Or.inl (by positivity))
  have hw := he.mul (((hh.div_const 2).const_mul (-(3 * Δ) / (8 * Real.pi * B))).mul hs)
  rw [one_mul] at hw
  apply hw.congr
  intro k
  have he' := word_growing_component ν Δ B z D (Gap.spread (a k) (R k)) R k A c l (x k) (y k)
  dsimp only at he'
  rw [Gap.ratioMesh_spread] at he'
  exact he'.symm

private theorem row_split (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (b : Spacing) (k : ℕ) (A : Tensor)
    (R : ℕ → ℕ+) (l : Fin n → Fin 2 ⊕ Tensor) (u : Site) (v : Fin n → Site) :
    word ν Δ B z D b k (growSlot A R l) (Fin.cons u v) =
      word ν Δ B z D b k (growSlot (component A .diagonal) R l) (Fin.cons u v) +
      word ν Δ B z D b k (growSlot (component A .shear) R l) (Fin.cons u v) := by
  let F := fun (i : Fin n) σ => reading Δ B z D b k (referenceSlot (l i))
    (QFTInfra.Lattice.MaximalCorrelation.translate (v i) σ)
  have hb := IsBoundedObservable.prod F (fun i =>
    (reading_bounded Δ B z b k (allowed_referenceSlot D integerMesh (l i))).translate (v i))
  have hi (c : Part) := (((readTensor_bounded Δ B z D b k (component A c)
    (fun _ => .growing R)).translate u).mul hb).integrable ν
  simp only [word, Fin.prod_univ_succ, growSlot, Fin.cons_zero, Fin.cons_succ, reading,
    Function.comp_apply]
  rw [readTensor_split D Δ B z b k A]
  refine Eq.trans ?_ (integral_add (hi .diagonal) (hi .shear))
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => add_mul _ _ _

/-- At every small fixed physical width, the growing reading realizes the
point-split expression with arbitrary reference spectators. -/
theorem grow_rows
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (ih : ∀ i : Fin 2, Reads ν Δ B z D G (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (ha : Vanishing a) (hx : Tendsto (fun k => position (a k) (x k)) atTop (𝓝 p))
    (hy : Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 q))
    (hinj : Function.Injective (Fin.cons p q)) (A : Tensor) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ R : ℕ → ℕ+, Tendsto R atTop atTop →
      Tendsto (fun k => (a k).val * ((R k).val : ℝ)) atTop (𝓝 t) →
      Tendsto (fun k => word ν Δ B z D (a k) k (growSlot A R l)
        (Fin.cons (x k) (y k))) atTop (𝓝 (splitStress G Δ B (Real.sqrt 2 * t) A p l q)) := by
  have ht : Tendsto (fun t : ℝ => Real.sqrt 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero, id_eq] using TendstoNhdsWithinIoi.const_mul
      (by positivity : 0 < Real.sqrt 2) (show Tendsto id (𝓝[>] 0) (𝓝[>] (0 : ℝ)) from tendsto_id)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (Splitting.eventually_injective hinj)]
    with t ht' hd
  intro R hR hu
  have hr := row_component hν hS h hD ih ha hR ht' hu hx hy hd A
  have hw := (hr .diagonal).add (hr .shear)
  rw [← splitStress_add, show component A .diagonal + component A .shear = A by
    simp [component]] at hw
  exact hw.congr fun k => (row_split ν Δ B z D (a k) k A R l (x k) (y k)).symm

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
