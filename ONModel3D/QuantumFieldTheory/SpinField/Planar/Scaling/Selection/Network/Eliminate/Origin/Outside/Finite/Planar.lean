module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Return the bounded preparation from ordered rows to the actual
unpermuted bit registers of a finite planar sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Finset MeasureTheory Matrix InnerProductSpace
open Equator.Loop.Time.Light
open Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Reset
open scoped Real Matrix.Norms.L2Operator

open UniqueCFT.Entropy
open Equator.Plane (Bit block block_mono block_sdiff layer word measurable_word)
open Equator.Plane.Bridge (Config Row hit)
open Wave (restrictBits)

variable {ν : ProbabilityMeasure Config} {A : Config → ℝ}
    {W X Z D : Finset Bit} {C δ : ℝ}

private theorem ordered_amplitude {I : Type} [Fintype I] (ν : ProbabilityMeasure Config)
    (A : Config → ℝ) (e : Row D ≃ I) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm)
      (amplitudeVector fun t =>
        √(deposit ν.toMeasure A (fun σ => e (readPattern D (word σ))) t)) =
      WithLp.toLp 2 (fun u => (√(∫ σ in hit u, A σ ∂ν.toMeasure) : ℂ)) := by
  ext u
  change (√(deposit ν.toMeasure A _ (e u)) : ℂ) = _
  have hs : {σ | e (readPattern D (word σ)) = e u} = hit u := by
    ext σ
    exact e.injective.eq_iff
  rw [deposit,hs]

set_option maxHeartbeats 600000 in
theorem planar_amplitude (hz : Z ⊆ W) (hw : W ⊆ D) (hx : X = D \ W)
    (hC : 0 ≤ C) (hA : Integrable A ν.toMeasure) (hA₀ : ∀ σ, 0 ≤ A σ)
    (h : Screened ν.toMeasure A (fun σ => readPattern W (word σ))
      (fun σ => readPattern X (word σ)) (restrictBits hz) C δ) :
    ∃ T : Matrix (Row W) (Row W) ℂ, ‖T‖ ≤ √(2*C) ∧
      ‖Wave.onRegion hw T
        (WithLp.toLp 2 fun u => (√(ν.toMeasure.real (hit u)) : ℂ)) -
        WithLp.toLp 2 (fun u => (√(∫ σ in hit u, A σ ∂ν.toMeasure) : ℂ))‖ ≤ exteriorError C δ := by
  subst hx
  let e := split (sdiff_disjoint : Disjoint (W \ Z) Z) (sdiff_union_of_subset hz)
  let E := (Mutual.subsetSplit hw).trans (e.prodCongr (Equiv.refl (Row (D \ W))))
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ E.symm
  have h' := h.project e (z' := Prod.snd) (fun _ => rfl)
  have hm : Measurable e := measurable_of_finite e
  obtain ⟨T,hT,hfit⟩ := h'.prepare hC hA hA₀
    (hm.comp (word_measurable measurable_word W)) (word_measurable measurable_word _)
  let L := Matrix.reindex e.symm e.symm T
  refine ⟨L,(norm_reindex _ T).trans_le hT,?_⟩
  let v (B : Config → ℝ) :=
    amplitudeVector fun j => √(deposit ν.toMeasure B (fun σ => E (readPattern D (word σ))) j)
  have h₁ : U (v (fun _ => 1)) =
      WithLp.toLp 2 (fun u : Row D => (√(ν.toMeasure.real (hit u)) : ℂ)) := by
    refine (ordered_amplitude ν (fun _ => 1) E).trans ?_
    ext u
    simp only [setIntegral_const,smul_eq_mul,mul_one]
  have h₂ : U (v A) =
      WithLp.toLp 2 (fun u : Row D => (√(∫ σ in hit u, A σ ∂ν.toMeasure) : ℂ)) :=
    ordered_amplitude ν A E
  have hL : U.conjStarAlgEquiv (Wave.rows (Row (D \ W)) T) = Wave.onRegion hw L :=
    Wave.conjugate_reindex E _
  rw [← h₁,← h₂,← hL,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    U.symm_apply_apply,← map_sub,U.norm_map]
  exact hfit

open Filter in
theorem planar_matrices {M : ℕ} (hC : 0 ≤ C)
    (hA : Integrable A ν.toMeasure) (hA₀ : ∀ σ, 0 ≤ A σ)
    {r : ℕ}
    (h : ∀ H ≥ M, ∀ᶠ k in atTop,
      Screened ν.toMeasure A (fun σ => readPattern (block k (layer M)) (word σ))
        (fun σ => readPattern (block k (layer H \ layer M)) (word σ))
        (restrictBits (block_mono (A := layer M \ layer r) le_rfl sdiff_subset)) C δ) :
    ∀ᶠ H in atTop, ∃ hs : layer M ⊆ layer H, ∀ᶠ k in atTop,
      ∃ T : Matrix (Row (block k (layer M))) (Row (block k (layer M))) ℂ,
        ‖T‖ ≤ √(2*C) ∧
        ‖Wave.onRegion (block_mono le_rfl hs) T
          (WithLp.toLp 2 fun u => (√(ν.toMeasure.real (hit u)) : ℂ)) -
          WithLp.toLp 2 (fun u => (√(∫ σ in hit u, A σ ∂ν.toMeasure) : ℂ))‖ ≤ exteriorError C δ := by
  filter_upwards [Equator.Plane.Limit.eventually_layer (layer M),eventually_ge_atTop M]
    with H hs hH
  exact ⟨hs,(h H hH).mono fun k hk =>
    planar_amplitude _ (block_mono le_rfl hs) (block_sdiff _ _ _) hC hA hA₀ hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
