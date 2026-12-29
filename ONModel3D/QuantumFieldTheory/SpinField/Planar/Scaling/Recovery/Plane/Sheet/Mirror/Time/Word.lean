module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Slab

/-! A classical slab can be inserted on either side of the middle quantum block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (upper)
open Scaling.Equator.Loop.Time.Light.Plane (Whole step)
open scoped ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
  {A T B : Whole ν →L[ℂ] Whole ν}

private structure Future where
  value : Config → ℂ
  measurable : Measurable[observed 2 (upper 0 0)] value
  bounded : Bounded value

private def Future.project (ν : ProbabilityMeasure Config) (V : Future) : Whole ν :=
  Time.project (readLp ν V.value V.measurable V.bounded)

private def Future.block (b : Block hν B) : Future := ⟨b.value,b.future,b.bounded⟩

private def Future.quantum (z : Block hν T) (V : Future) {m : ℕ} (hm : 0 < m) : Future where
  value σ := z.value σ * translate (2*m:ℕ) V.value σ
  measurable := z.future.mul (future_at_zero
    (read_future_after V.value (2*m) (by omega) V.measurable))
  bounded := z.bounded.mul (V.bounded.comp _)

private def Future.classical {w : ℕ} (D : SlabRead w) (V : Future) (m : ℕ) : Future where
  value σ := D.complex σ * translate w (translate (2*m:ℕ) V.value) σ
  measurable := D.future.mul (future_after_nonneg (future_after_nonneg V.measurable))
  bounded := D.bounded.mul ((V.bounded.comp _).comp _)

private theorem Future.project_block (b : Block hν B) :
    (block b).project ν = B (Ω(ν)) := b.project_value

private theorem Future.project_quantum (z : Block hν T) (V : Future) {m : ℕ} (hm : 0 < m) :
    (quantum z V hm).project ν = T ((step hν ^ m) (V.project ν)) := by
  have hV := read_future_after V.value (2*m) (by omega) V.measurable
  unfold quantum project
  rw [z.apply_project _ hV (V.bounded.comp _),future_read hν _ _ V.measurable V.bounded hV,
    forward_step_pow]

private theorem Future.project_classical {w : ℕ} (D : SlabRead w) (V : Future) (m : ℕ) :
    (classical D V m).project ν = slab hν w D.value D.measurable D.bound ((step hν ^ m) (V.project ν)) := by
  have hV : Measurable[observed 2 (upper 0 0)] (translate (2*m:ℕ) V.value) := future_after_nonneg V.measurable
  unfold classical project
  rw [D.apply_project hν _ hV (V.bounded.comp _),future_read hν _ _ V.measurable V.bounded hV,
    forward_step_pow]

private theorem Future.expect (a : Block hν A) (V : Future) {m : ℕ} (hm : 0 < m) :
    (∫ σ, a.value σ * translate (2*m:ℕ) V.value σ ∂ν.toMeasure) =
      ⟪A.adjoint (Ω(ν)),(step hν ^ m) (V.project ν)⟫ := by
  have hV := read_future_after V.value (2*m) (by omega) V.measurable
  rw [a.expect _ hV (V.bounded.comp _),future_read hν _ _ V.measurable V.bounded hV,
    forward_step_pow,project]

private theorem translate_mul (m : ℤ) (F G : Config → ℂ) :
    translate m (fun σ => F σ * G σ) = fun σ => translate m F σ * translate m G σ := rfl

theorem triple_slab_left (a : Block hν A) (z : Block hν T) (b : Block hν B)
    {w : ℕ} (D : SlabRead w) {l k : ℕ} (r : ℕ) (hl : 0 < l) (hk : 0 < k) :
    (∫ σ, a.value σ * translate (2*l:ℕ) D.complex σ * translate (2*l+w+2*r:ℕ) z.value σ *
      translate (2*l+w+2*r+2*k:ℕ) b.value σ ∂ν.toMeasure) =
    ⟪A.adjoint (Ω(ν)),(step hν ^ l) (slab hν w D.value D.measurable D.bound
      ((step hν ^ r) (T ((step hν ^ k) (B (Ω(ν)))))))⟫ := by
  have h := (Future.classical D (Future.quantum z (Future.block b) hk) r).expect a hl
  rw [Future.project_classical (hν := hν),Future.project_quantum,Future.project_block] at h
  simpa only [Future.classical,Future.quantum,Future.block,translate_mul,translate_add,
    ← Nat.cast_add,Nat.add_assoc,mul_assoc] using h

theorem triple_slab_right (a : Block hν A) (z : Block hν T) (b : Block hν B)
    {w : ℕ} (D : SlabRead w) {l r : ℕ} (k : ℕ) (hl : 0 < l) (hr : 0 < r) :
    (∫ σ, a.value σ * translate (2*l:ℕ) z.value σ * translate (2*l+2*r:ℕ) D.complex σ *
      translate (2*l+2*r+w+2*k:ℕ) b.value σ ∂ν.toMeasure) =
    ⟪A.adjoint (Ω(ν)),(step hν ^ l) (T ((step hν ^ r) (slab hν w D.value D.measurable D.bound
      ((step hν ^ k) (B (Ω(ν)))))))⟫ := by
  have h := (Future.quantum z (Future.classical D (Future.block b) k) hr).expect a hl
  rw [Future.project_quantum,Future.project_classical (hν := hν),Future.project_block] at h
  simpa only [Future.classical,Future.quantum,Future.block,translate_mul,translate_add,
    ← Nat.cast_add,Nat.add_assoc,mul_assoc] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
