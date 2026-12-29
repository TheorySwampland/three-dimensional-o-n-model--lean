module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Limit

/-! Strong convergence from the common discrete plane and the shared
continuum record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Filter MeasureTheory
open Separation.Transfer (Square)
open scoped Topology

open Separation.Boundary (Markov)
open Critical QFTInfra.Foundation
open Strong.Magnetic (info)
open Strong.Exterior (Cylinder)

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {U V : Set (Point 2)} {X Y : Field 2 → ℝ} {Z W : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure ρ] in
theorem Tested.change {A B : ℕ → Ξ → ℝ} {x : Ξ → ℝ}
    (ht : Tested ρ A x) (he : ∀ n, A n =ᵐ[ρ] B n) : Tested ρ B x := by
  intro ε hε
  obtain ⟨H,h,hH,hd,hconv⟩ := ht ε hε
  refine ⟨H,h,hH,hd,hconv.congr fun n => integral_congr_ae ?_⟩
  filter_upwards [he n] with ξ hξ
  rw [hξ]

/-- Two readings on opposite sides with a common discrete prediction.
The limiting record is only required to be the common Markov record.
There is no action of reflection assumed on the record itself. -/
theorem Realization.split (r : Realization ρ ν μ π G F)
    (J : Set.Iic (inferInstanceAs (MeasurableSpace (Field 2)))) (hi : I ≤ m)
    (hj : Markov μ.toMeasure (info U) (info V) J.val)
    (hX : MemLp X 2 μ.toMeasure) (hY : MemLp Y 2 μ.toMeasure)
    (hx : Measurable[info U] X) (hy : Measurable[info V] Y)
    (hZ : ∀ n, MemLp (Z n) 2 ν) (hW : ∀ n, MemLp (W n) 2 ν)
    (hc : Square ρ (fun n => Z n ∘ π n) (X ∘ G))
    (hd : Square ρ (fun n => W n ∘ π n) (Y ∘ G))
    (hs : ∀ H, Cylinder V H → ∀ n,
      ν[Z n * (H ∘ F n) | I] =ᵐ[ν] ν[Z n | I] * ν[H ∘ F n | I])
    (ht : ∀ H, Cylinder U H → ∀ n,
      ν[W n * (H ∘ F n) | I] =ᵐ[ν] ν[W n | I] * ν[H ∘ F n | I])
    (hp : ∀ n, ν[Z n * W n | I] =ᵐ[ν] ν[Z n | I] * ν[W n | I])
    (he : ∀ n, ν[W n | I] =ᵐ[ν] ν[Z n | I]) :
    Square ρ (fun n => ν[Z n | I] ∘ π n) (μ.toMeasure[X | J.val] ∘ G) := by
  have h₁ := hX.condExp (m := J.val) one_le_two
  have h₂ := hY.condExp (m := J.val) one_le_two
  have hA := ((hj.shared _ h₁).mp stronglyMeasurable_condExp.aestronglyMeasurable).2
  have hB := ((hj.shared _ h₂).mp stronglyMeasurable_condExp.aestronglyMeasurable).1
  have hm := hx.stronglyMeasurable.aestronglyMeasurable (μ := μ.toMeasure)
  have hn := hy.stronglyMeasurable.aestronglyMeasurable (μ := μ.toMeasure)
  have ht₁ := r.tested J hi hX hZ hc hA hs (fun H hH =>
    hj.factor X H hm hH.measurable.stronglyMeasurable.aestronglyMeasurable hX
      (hH.memLp μ.toMeasure))
  have ht₂ := r.tested J hi hY hW hd hB ht (fun H hH =>
    transpose (hj.factor H Y hH.measurable.stronglyMeasurable.aestronglyMeasurable hn
      (hH.memLp μ.toMeasure) hY))
  have he' (n) : ν[W n | I] ∘ π n =ᵐ[ρ] ν[Z n | I] ∘ π n :=
    (r.mesh n).quasiMeasurePreserving.ae (he n)
  refine (paired (h₁.comp_measurePreserving r.field) (h₂.comp_measurePreserving r.field)
    (fun n => ((hZ n).condExp (m := I) one_le_two).comp_measurePreserving (r.mesh n))
    ht₁ (ht₂.change he') ?_).1
  simp only [Function.comp_apply]
  rw [pull_both r.field hj.le hX hY (hj.factor X Y hm hn hX hY)]
  refine (pairing hc hd).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← pull_both (r.mesh n) hi (hZ n) (hW n) (hp n)]
  refine integral_congr_ae ?_
  filter_upwards [he' n] with ξ hξ
  simp only [Function.comp_apply] at hξ
  rw [hξ,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
