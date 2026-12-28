module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Trim

/-!
# A uniform norm bound from the physical second moment

Magnify both the original and the inverted placement by one common
factor before rounding. Cauchy's inequality then only needs the
ordinary second moments of the two transported magnetic windows.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

open Stress.Geometry

theorem Model.identity (hp : Model K F φ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (ha : 0 < A) :
    PairRule K Δ (ContinuousLinearMap.id ℝ _) F F φ φ
      (fun x => A • inversion (F x)) (fun x => A • F x)
      (fun x => A^Δ * inverseWeight Δ F φ x) (fun x => A^Δ * φ x) := by
  intro m k l q x y hx hy
  have hi : Function.Injective (Fin.append (inversion ∘ F ∘ x) (F ∘ y)) :=
    ((hp.good hx).word l).joint_distinct ((hp.good hy).word q)
  constructor
  · have he : Fin.append ((fun x => A • inversion (F x)) ∘ x) ((fun x => A • F x) ∘ y) =
        A • Fin.append (inversion ∘ F ∘ x) (F ∘ y) := by
      funext i
      cases i using Fin.addCases <;> simp
    rw [he]
    exact fun _ _ h => hi (smul_right_injective _ ha.ne' h)
  · rw [ContinuousLinearMap.id_apply, point_pair hc l q (hp.good hx) (hp.good hy)]
    exact magnify (magnetic_conformal hc) ha l q _ _ _ _ hi

theorem norm_bound {X Y : Observable} {B : ℝ} {u : Hilbert K Δ}
    (hx : Continuous X) (hy : Continuous Y)
    (h₁ : (∫ σ, |X σ|^2 ∂ν.toMeasure) ≤ B + ε / 2)
    (h₂ : (∫ σ, |Y σ|^2 ∂ν.toMeasure) ≤ B + ε / 2)
    (hd : |defect ν (ContinuousLinearMap.id ℝ _) X u Y u| ≤ ε / 2) :
    ‖u‖^2 ≤ B + ε := by
  have ha := (hx.abs.pow 2).integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _)
  have hb := (hy.abs.pow 2).integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _)
  have hh := integral_mono (((hx.mul hy).integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul 2) (ha.add hb)
    (fun σ => by simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, sq_abs]; nlinarith [sq_nonneg (X σ - Y σ)])
  simp only [Pi.add_apply, integral_const_mul, integral_add ha hb] at hh
  simp only [Pi.pow_apply, Pi.mul_apply] at hh
  rw [defect, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hd
  linarith only [h₁, h₂, hh, (abs_le.mp hd).1]

theorem Model.square (hp : Model K F φ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ r in atTop,
      ∀ P : Poly r, P.Bound ν d C →
        ‖table K Δ F φ z δ P‖^2 ≤ (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) + ε := by
  have hc := magneticExtension_conformal hν hS h
  have hi : Transport.Placement K (inversion ∘ F) (inverseWeight Δ F φ) :=
    hp.1.invert (magnetic_conformal hc) (fun _ hx => (hp.2 _ hx).1)
  have ht : Tendsto (fun j : ℕ => j) atTop atTop := tendsto_id
  obtain ⟨a,ha,⟨A,t₁⟩,B,t₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Transport.rounded_transport hν hS h ht hi).and
      (Transport.rounded_transport hν hS h ht hp.1))).exists
  obtain ⟨δ₁,hδ₁,he₁⟩ := trimMap_bound hν hS h ht t₁ d hC (half_pos he)
  obtain ⟨δ₂,hδ₂,he₂⟩ := trimMap_bound hν hS h ht t₂ d hC (half_pos he)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ hd
  have hcmp := (hp.identity hc ha).agreement hν hS h hp hp
    (tracks_placed ht hi a Δ) (tracks_placed ht hp.1 a Δ) ht hδ hδ
  filter_upwards [he₁, he₂, hcmp.tables hν hS h ht d hC (half_pos he)]
    with r hr₁ hr₂ hpair P hP
  exact norm_bound (P.continuous_trimMapEval _ _ _) (P.continuous_trimMapEval _ _ _)
    (hr₁ δ hδ (hd.trans (min_le_left _ _)) P hP)
    (hr₂ δ hδ (hd.trans (min_le_right _ _)) P hP)
    (hpair P P hP hP)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
