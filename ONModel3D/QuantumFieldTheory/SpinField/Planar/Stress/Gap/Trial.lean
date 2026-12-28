module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face

/-!
# Magnetic readings of a template at a moving physical width

Both width and exterior spins are allowed to move through the limit.
The magnetic normalization left by the finite expansion tends to one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

variable {m : ℕ} {x : ℕ → Fin m → Site} {y : Config 2 m} {a : ℕ → Spacing}
    {R : ℕ → ℕ+} {t : ℝ}

/-- The physical, signed lattice representative. -/
def trial (Δ B : ℝ) (z : Spacing → Spacing) (c : Part) (b : Spacing) (r : ℕ+) : Observable :=
  (-b.val⁻¹ ^ 3) • template Δ B z r (polarization c)

def spread (b : Spacing) (r : ℕ+) : Spacing :=
  ⟨b.val * r.val, mul_pos b.property (Nat.cast_pos.mpr r.property)⟩

theorem ratioMesh_spread (b : Spacing) (r : ℕ+) : ratioMesh (spread b r) r = b := by
  ext
  simp only [ratioMesh, spread, mul_assoc,
    mul_inv_cancel₀ (Nat.cast_pos.mpr r.property : 0 < (r.val : ℝ)).ne', mul_one]

def shifted (t : ℝ) (y : Config 2 m) (j : Fin 3) (s : Bool) : Config 2 (m+2) :=
  let v := (Real.sqrt 2 * t) • faceDirection j s
  Fin.cons v (Fin.cons (-v) y)

theorem tendsto_shifted (ht : Tendsto (fun k => (spread (a k) (R k)).val) atTop (𝓝 t))
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y))
    (j : Fin 3) (s : Bool) :
    Tendsto (fun k => let v := offset (R k).val j s
      position (a k) ∘ Fin.cons v (Fin.cons (-v) (x k))) atTop (𝓝 (shifted t y j s)) := by
  have hv : Tendsto (fun k => position (a k) (offset (R k).val j s)) atTop
      (𝓝 ((Real.sqrt 2 * t) • faceDirection j s)) := by
    refine ((ht.const_mul (Real.sqrt 2)).smul_const _).congr fun k => ?_
    rw [position_offset, mul_assoc]
    rfl
  simp only [Stencil.position_cons, position_neg_site]
  exact Stencil.tendsto_cons hv (Stencil.tendsto_cons hv.neg hx)

theorem trial_pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (c : Part) (b : Spacing) (r : ℕ+)
    (l : Fin m → Fin 2) (x : Fin m → Site) :
    let u := (spread b r).val
    pairing ν (trial Δ B z c b r) (spinWord z b l x) =
      (u ^ (-2 * Δ) * ((z (inverseWidth r)).val / (z b).val) ^ 2) *
        ((-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * u)) ^ (2 * Δ - 3) / 2) *
          ∑ j : Fin 3, ∑ s : Bool, weight (polarization c) j s *
            ∑ i : Fin 2, (z b).val ^ (m + 2) *
              spinMoment ν (Fin.cons i (Fin.cons i l))
                (Fin.cons (offset r.val j s) (Fin.cons (-(offset r.val j s)) x))) := by
  have he := Expansion.template_product ν Δ B z (spread b r) r c l x
  dsimp only at he ⊢
  rw [ratioMesh_spread] at he
  rw [← he, pairing, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [trial, spinWord, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
  ring

/-- Convergence to the separated two-spin expression. -/
theorem trial_limit_of_magnetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ m (l : Fin m → Fin 2) (p : Config 2 m), Function.Injective p →
      G m (.inl ∘ l) p = K m l p)
    (ha : Vanishing a) (hr : Tendsto R atTop atTop) (hp : 0 < t)
    (ht : Tendsto (fun k => (spread (a k) (R k)).val) atTop (𝓝 t))
    (c : Part) (l : Fin m → Fin 2) (hy : ∀ j s, Function.Injective (shifted t y j s))
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => pairing ν (trial Δ B z c (a k) (R k)) (spinWord z (a k) l (x k)))
      atTop (𝓝 (splitStress G Δ B (Real.sqrt 2 * t) (polarization c) 0 (.inl ∘ l) y)) := by
  have he := tendsto_splitMagnetic_moving hν hS h hr hp ht
  simp only [ratioMesh_spread] at he
  have hg (j : Fin 3) (s : Bool) (i : Fin 2) :=
    spinKernelLimit_of_conformal hν hS h (m+2) (Fin.cons i (Fin.cons i l))
      (shifted t y j s) (hy j s) _ ha _ (tendsto_shifted ht hx j s)
  have ht' := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_finsetSum Finset.univ fun s _ =>
      (tendsto_finsetSum Finset.univ fun i _ => hg j s i).const_mul (weight (polarization c) j s)
  have hh := ((ht.const_mul (Real.sqrt 2)).const_mul 2).rpow_const
    (p := 2 * Δ - 3) (Or.inl (by positivity))
  have hw := he.mul (((hh.div_const 2).const_mul (-(3 * Δ) / (8 * Real.pi * B))).mul ht')
  rw [one_mul] at hw
  simp only [trial_pairing]
  convert hw using 2
  · rfl
  unfold splitStress
  simp only [zero_add, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Fin.comp_cons] using!
    hm _ (Fin.cons i (Fin.cons i l)) _ (hy j s)

theorem trial_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T)
    (ha : Vanishing a) (hr : Tendsto R atTop atTop) (hp : 0 < t)
    (ht : Tendsto (fun k => (spread (a k) (R k)).val) atTop (𝓝 t))
    (c : Part) (l : Fin m → Fin 2) (hy : ∀ j s, Function.Injective (shifted t y j s))
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => pairing ν (trial Δ B z c (a k) (R k)) (spinWord z (a k) l (x k)))
      atTop (𝓝 (splitStress G Δ B (Real.sqrt 2 * t) (polarization c) 0 (.inl ∘ l) y)) :=
  trial_limit_of_magnetic hν hS h hT.magnetization ha hr hp ht c l hy hx


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
