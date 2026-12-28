module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn

/-!
# Exchanging two coordinates

The permuted kernel is again a neutral vector. Components are permuted
together with the positions, so no sign appears. Its radial vectors are the
images of the given ones under the orthogonal map of the permutation.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Positive (Magnetic outside)
open Stress.Multiple.Expansion (Mode)
open scoped Topology RealInnerProductSpace
open Stress.Insertion.Radial (spatial spatial_state spatial_inner flow flow_state state Good UnitRadius
  BoundedOrbit clm_ext_vector vector_eq_state inv_spatial energy)
open Matrix

variable {K : Kernel 2} {Δ : ℝ} {n : ℕ} {τ : Equiv.Perm (Fin 3)} {D : VectorKernel}
    {v : Fin 3 → Magnetic K Δ}

/-- The point with permuted coordinates. -/
@[expose] def turned (τ : Equiv.Perm (Fin 3)) (x : Point 2) : Point 2 := fun i => x (τ i)

@[expose] def turnMatrix (τ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => if τ i = k then 1 else 0

theorem turnMatrix_mulVec (τ : Equiv.Perm (Fin 3)) (x : Point 2) : turnMatrix τ *ᵥ x = turned τ x := by
  funext i
  simp [turnMatrix, turned, Matrix.mulVec, dotProduct]

theorem turnMatrix_orthogonal (τ : Equiv.Perm (Fin 3)) : (turnMatrix τ)ᵀ * turnMatrix τ = 1 := by
  ext i k
  rw [Matrix.mul_apply, ← Equiv.sum_comp τ⁻¹]
  simp [turnMatrix, Matrix.one_apply, eq_comm]

theorem turned_radius (τ : Equiv.Perm (Fin 3)) (x : Point 2) : radius (turned τ x) = radius x := by
  rw [radius, radius]
  exact congrArg Real.sqrt (Equiv.sum_comp τ fun i => x i ^ 2)

@[expose] def turnEquiv (τ : Equiv.Perm (Fin 3)) : Point 2 ≃L[ℝ] Point 2 :=
  (LinearEquiv.funCongrLeft ℝ ℝ τ).toContinuousLinearEquiv

theorem turnEquiv_apply (τ : Equiv.Perm (Fin 3)) (x : Point 2) : turnEquiv τ x = turned τ x := rfl

theorem turned_free {x : Point 2} {y : Config 2 n} (h : Free x y) :
    Free (turned τ x) (fun k => turned τ (y k)) :=
  ⟨fun _ _ he => h.1 ((turnEquiv τ).injective he), fun k he => h.2 k ((turnEquiv τ).injective he)⟩

theorem turned_preserving (τ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (turned τ) (volume : Measure (Point 2)) volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) τ⁻¹
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) τ⁻¹) = turned τ := by
    funext x i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => ℝ) τ⁻¹ x (τ i)
    simpa [turned] using hh
  rwa [he] at h

theorem integral_turned (τ : Equiv.Perm (Fin 3)) (F : Point 2 → ℝ) :
    (∫ x, F (turned τ x)) = ∫ x, F x := by
  let E : Point 2 ≃ᵐ Point 2 := (turnEquiv τ).toHomeomorph.toMeasurableEquiv
  have h : MeasurePreserving E volume volume := turned_preserving τ
  exact h.integral_comp' F

/-- The kernel read in permuted coordinates. -/
@[expose] def turnKernel (τ : Equiv.Perm (Fin 3)) (D : VectorKernel) : VectorKernel :=
  fun i n l x y => D (τ i) n l (turned τ x) (fun k => turned τ (y k))

theorem spatial_flow (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1)
    {t : ℝ} (ht : UnitRadius t) (x : Magnetic K Δ) :
    flow (magneticExtension K) Δ t (spatial (magneticExtension K) Δ Q x) =
      spatial (magneticExtension K) Δ Q (flow (magneticExtension K) Δ t x) := by
  refine congrArg (fun A : Magnetic K Δ →L[ℝ] Magnetic K Δ => A x)
    (clm_ext_vector (u := (flow (magneticExtension K) Δ t).comp (spatial (magneticExtension K) Δ Q))
      (v := (spatial (magneticExtension K) Δ Q).comp (flow (magneticExtension K) Δ t)) fun a => ?_)
  have hs : Good (t • a.point) := a.good.shrink ht.1 ht.2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, vector_eq_state,
    spatial_state hc hQ _ a.good, flow_state hc hb ht _ (a.good.spatial hQ),
    flow_state hc hb ht _ a.good, map_smul, spatial_state hc hQ _ hs]
  congr 2
  funext k
  exact (Matrix.mulVec_smul Q t (a.point k)).symm

theorem spatial_outside (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) (ho : ∀ k, 1 < radius (y k)) :
    spatial (magneticExtension K) Δ Q (outside K Δ l y) = outside K Δ l (Q.mulVec ∘ y) := by
  have hg : Good (inversion ∘ y) := (Insertion.Radial.external l hy ho).good
  rw [outside, outside, map_smul, spatial_state hc hQ l hg]
  have hv : inversion ∘ (Q.mulVec ∘ y) = Q.mulVec ∘ (inversion ∘ y) :=
    funext fun k => inv_spatial hQ (y k)
  rw [hv]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Function.comp_apply, inv_spatial hQ, Stress.Geometry.radius_mulVec hQ]

theorem turned_flip (hτ : ∀ i, τ (τ i) = i) (j : Fin 3) (x : Point 2) :
    turned τ (flip j x) = flip (τ j) (turned τ x) := by
  funext i
  by_cases h : i = τ j
  · subst i
    simp [turned, flip, hτ]
  · have h' : τ i ≠ j := fun he => h (by rw [← he, hτ])
    simp [turned, flip, h, h']

theorem turned_axis (i : Fin 3) :
    turned τ (Pi.single (τ i) 1) = Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst k
    simp [turned]
  · have h' : τ k ≠ τ i := fun he => h (τ.injective he)
    simp [turned, h, h']

/-- A neutral vector stays neutral when two coordinates are exchanged. -/
theorem turn_neutral (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ) (hD : Neutral K Δ D v) (hτ : ∀ i, τ (τ i) = i) :
    Neutral K Δ (turnKernel τ D)
      (fun i => spatial (magneticExtension K) Δ (turnMatrix τ) (v (τ i))) where
  energy i t ht := by rw [spatial_flow hc hb (turnMatrix_orthogonal τ) ht, hD.energy (τ i) t ht, map_smul]
  represents i n l y hy ho := by
    have ho' (k) : 1 < radius (turned τ (y k)) := by rw [turned_radius]; exact ho k
    have hy' : Function.Injective fun k => turned τ (y k) := fun _ _ he =>
      hy ((turnEquiv τ).injective he)
    have he : outside K Δ l y = spatial (magneticExtension K) Δ (turnMatrix τ)
        (outside K Δ l fun k => turned τ (y k)) := by
      rw [spatial_outside hc (turnMatrix_orthogonal τ) l hy' ho']
      refine congrArg (outside K Δ l) (funext fun k => ?_)
      rw [Function.comp_apply, turnMatrix_mulVec]
      funext i
      simp only [turned, hτ]
    rw [he, spatial_inner hc (turnMatrix_orthogonal τ), hD.represents (τ i) n l _ hy' ho']
    rfl
  translate i n l x y h w := hD.translate (τ i) n l _ _ (turned_free h) (turned τ w)
  scale i n l x y h t ht := hD.scale (τ i) n l _ _ (turned_free h) t ht
  mirror i j n l x y h := by
    have hh := hD.mirror (τ i) (τ j) n l _ _ (turned_free (τ := τ) h)
    simp only [τ.injective.eq_iff] at hh
    have h₁ : turnKernel τ D i n l (flip j x) (flip j ∘ y) =
        D (τ i) n l (flip (τ j) (turned τ x)) (flip (τ j) ∘ fun k => turned τ (y k)) := by
      simp only [turnKernel, Function.comp_def, turned_flip hτ]
    exact h₁.trans hh
  continuous i n l := by
    let Φ (p : Point 2 × Config 2 n) : Point 2 × Config 2 n :=
      (turned τ p.1, fun k => turned τ (p.2 k))
    have hm : Set.MapsTo Φ {p | Free p.1 p.2} {p | Free p.1 p.2} := fun p hp => turned_free hp
    refine (hD.continuous (τ i) n l).comp (Continuous.continuousOn ?_) hm
    exact ((turnEquiv τ).continuous.comp continuous_fst).prodMk (continuous_pi fun k =>
      (turnEquiv τ).continuous.comp ((continuous_apply k).comp continuous_snd))
  charge n l y hy ξ hξ hs := by
    let η : RealTest := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (turnEquiv τ) ξ
    have hη (x : Point 2) : HasFDerivAt ⇑η
        ((fderiv ℝ ⇑ξ (turned τ x)).comp (turnEquiv τ : Point 2 →L[ℝ] Point 2)) x :=
      ((ξ.differentiableAt (x := turned τ x)).hasFDerivAt).comp x (turnEquiv τ).hasFDerivAt
    have hi (i : Fin 3) : (∫ x, fderiv ℝ ⇑ξ x (Pi.single i 1) * turnKernel τ D i n l x y) =
        ∫ x, fderiv ℝ ⇑η x (Pi.single (τ i) 1) * D (τ i) n l x (fun k => turned τ (y k)) := by
      rw [← integral_turned τ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have h₁ : turned τ (turned τ x) = x := funext fun i => congrArg x (hτ i)
      have h₂ : fderiv ℝ ⇑η x (Pi.single (τ i) 1) = fderiv ℝ ⇑ξ (turned τ x) (Pi.single i 1) := by
        rw [(hη x).fderiv]
        exact congrArg (fderiv ℝ ⇑ξ (turned τ x)) (turned_axis i)
      simp only [turnKernel, h₁, h₂]
    simp only [hi]
    rw [Equiv.sum_comp τ fun i =>
      ∫ x, fderiv ℝ ⇑η x (Pi.single i 1) * D i n l x (fun k => turned τ (y k))]
    refine hD.charge n l _ (fun _ _ he => hy ((turnEquiv τ).injective he)) η
      (hξ.comp_homeomorph (turnEquiv τ).toHomeomorph) fun k => ?_
    have ht : Tendsto (turned τ) (𝓝 (turned τ (y k))) (𝓝 (y k)) := by
      have h := (turnEquiv τ).continuous.tendsto (turned τ (y k))
      rwa [turnEquiv_apply, show turned τ (turned τ (y k)) = y k from
        funext fun i => congrArg (y k) (hτ i)] at h
    filter_upwards [ht.eventually (hs k)] with x hx
    rw [(hη x).fderiv, hx, ContinuousLinearMap.zero_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
