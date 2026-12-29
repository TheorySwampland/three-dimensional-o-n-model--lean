module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! Each time-zero component trace is approximated by lattice readings with the original spatial support. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color

open Critical Collision Filter MeasureTheory NonGaussian StatisticalMechanics UniqueCFT.Entropy
open Critical.Rotation (Plane)
open Equator.Loop.Time
open Equator.Plane (place)
open Recovery.Plane (space)
open Recovery.Strong.Mesh (field)
open scoped ContDiff Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : State} {Q : FieldLaw 2} {M : MomentFamily 2} {S : LatticeFamily}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {a : ℕ → Spacing}
    {p : RealTest} {ψ : Plane → ℝ} {q : ℝ}

/-- Read one magnetic component of the pinned or ordinary lattice field. -/
@[expose] def sample (S : LatticeFamily) (z : UnitFn) (a : Spacing) (i : Fin (2 : ℕ+))
    (F : RealTest) (b : Bool) (σ : SpinConfiguration 2) : ℝ :=
  field S z a (Trace.freeze b σ) (componentTest i F)

theorem measurable_sample (hS : IsRawField S) (z : UnitFn) (a : Spacing) (i : Fin (2 : ℕ+))
    (F : RealTest) (b : Bool) : Measurable (sample S z a i F b) :=
  (continuous_eval_const (componentTest i F)).measurable.comp
    (((lattice_scaled hS z a).1).comp (Trace.continuous_freeze b).measurable)

theorem sample_rotate (hS : IsRawField S) (z : UnitFn) (a : Spacing) (i : Fin (2 : ℕ+))
    (F : RealTest) (b : Bool) (σ : SpinConfiguration 2) :
    Trace.sample S z a F b (rotate (frame i).symm σ) = sample S z a i F b σ := by
  change field S z a (rotate (frame i).symm (Trace.freeze b σ)) (componentTest 0 F) = _
  rw [mesh_rotate hS,fieldRotate_apply,frame_component]
  rfl

theorem slab_sample_cost
    (r : Recovery.Plane.Realization ρ ν.toMeasure Q π G (fun j => field S (probeUnit ν S p) (a j)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ t > (0 : ℝ), line Q t ≤ line Q 1 * t ^ (-q))
    (i : Fin (2 : ℕ+)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun m => fieldLeg hm i (slabTest m hψ hc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      Integrable (fun ξ => (sample S (probeUnit ν S p) (a n) i (slabTest m hψ hc) true
        (π n ξ) - X (G ξ)) ^ 2) ρ ∧
      (∫ ξ, (sample S (probeUnit ν S p) (a n) i (slabTest m hψ hc) true
        (π n ξ) - X (G ξ)) ^ 2 ∂ρ) ≤ ε := by
  have ho := cluster_orthogonal hν hS hQ
  obtain ⟨Y₀,hY₀⟩ := slab_trace_exists hν hS ha hl hp hQ hm hψ hc hq h₂ hy hd
  obtain ⟨X₀,hM₀,hX₀⟩ := slab_trace_real hm hψ hc hY₀
  obtain ⟨Z,hZ,_,hXZ⟩ := trace_rotate hm ho i hψ hc hY₀ hM₀.measurable hX₀
  rw [tendsto_nhds_unique hZ hY] at hXZ
  have he : (X₀ ∘ fieldRotate (frame i)) =ᵐ[Q.toMeasure] X := by
    filter_upwards [hXZ,hX] with w h₁ h₂'
    exact Complex.ofReal_injective (h₁.symm.trans h₂')
  have hG := r.field.quasiMeasurePreserving.ae_eq_comp he
  let r' := realization_rotate hν hS ho (frame i) r
  have hcost := Margin.slab_sample_cost r' hν hS hp ha hl hQ hm hq h₂ hy hd hψ hc hY₀ hX₀ hε
  filter_upwards [hcost] with m hm'
  filter_upwards [hm'] with n hn
  have hE : (fun ξ => (Trace.sample S (probeUnit ν S p) (a n) (slabTest m hψ hc) true
      (rotate (frame i).symm (π n ξ)) - X₀ (fieldRotate (frame i) (G ξ))) ^ 2) =ᵐ[ρ]
      fun ξ => (sample S (probeUnit ν S p) (a n) i (slabTest m hψ hc) true
        (π n ξ) - X (G ξ)) ^ 2 := by
    filter_upwards [hG] with ξ hξ
    change X₀ (fieldRotate (frame i) (G ξ)) = X (G ξ) at hξ
    rw [sample_rotate hS,hξ]
  exact ⟨hn.1.congr hE,(integral_congr_ae hE).symm.trans_le hn.2⟩

/-- The true pinned lattice approximants depend only on sites in the prescribed spatial rectangle. -/
theorem slab_local
    (r : Recovery.Plane.Realization ρ ν.toMeasure Q π G (fun j => field S (probeUnit ν S p) (a j)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ t > (0 : ℝ), line Q t ≤ line Q 1 * t ^ (-q))
    (i : Fin (2 : ℕ+)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun m => fieldLeg hm i (slabTest m hψ hc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    {t : ℕ → ℝ} (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {d e : ℂ} (hs : Transfer.planeComplex '' tsupport ψ ⊆ Light.Plane.rectangle d e) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∃ (A : Finset Sweep.Site) (W : SpinConfiguration 2 → ℝ),
        Measurable W ∧ (∀ x ∈ A, Light.Plane.samplePoint t n x ∈ Light.Plane.rectangle d e) ∧
        DependsOn W (place '' (A : Set Sweep.Site)) ∧
        Integrable (fun ξ => (W (π n ξ) - X (G ξ)) ^ 2) ρ ∧
        (∫ ξ, (W (π n ξ) - X (G ξ)) ^ 2 ∂ρ) ≤ ε := by
  intro ε hε
  obtain ⟨m,hm'⟩ := (slab_sample_cost r hν hS hp ha hl hQ hm hq h₂ hy hd i hψ hc hY hX hε).exists
  filter_upwards [hm'] with n hn
  obtain ⟨A,⟨u,v,hsub,hA⟩,hdep⟩ :=
    Transfer.slab_sample_inRect (V := pure (n,0,0)) hS (probeUnit ν S p) he
      (Set.Subset.refl _) hψ hc (Set.Subset.refl _) hs m
  rw [Ultrafilter.coe_pure,eventually_pure] at hA
  refine ⟨A n,_,measurable_sample hS _ _ _ _ _,fun x hx => hsub (hA x hx),?_,hn⟩
  intro σ τ hστ
  rw [← sample_rotate hS,← sample_rotate hS]
  exact hdep n fun j hj => Subtype.ext
    (congrArg (fun s : Spin 2 => (frame i).symm s.val) (hστ j hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color
end
