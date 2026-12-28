module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Motion

/-!
# Reflection of a coordinate on functions of the field

The reflection of one coordinate preserves the magnetic law. It acts as an
isometry on square-integrable functions and moves a region to its mirror
image. A reading at the mirror point of the reflected function differs by
the sign of the vector component only.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Shear.Net.Window (mass)
open Matrix

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ} {j : Fin 3}


/-- The matrix of the reflection. -/
@[expose] def flipMatrix (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i => if i = j then -1 else 1

theorem flipMatrix_symm (j : Fin 3) : (flipMatrix j)ᵀ = flipMatrix j := Matrix.diagonal_transpose _

theorem flipMatrix_orthogonal (j : Fin 3) : (flipMatrix j)ᵀ * flipMatrix j = 1 := by
  rw [flipMatrix_symm, flipMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

theorem flipMatrix_mulVec (j : Fin 3) (x : Point 2) : flipMatrix j *ᵥ x = flip j x := by
  funext i
  rw [flipMatrix, Matrix.mulVec_diagonal]
  by_cases h : i = j
  · subst i
    simp [flip]
  · simp [flip, h]

theorem flip_flip (j : Fin 3) (x : Point 2) : flip j (flip j x) = x := by
  funext i
  by_cases h : i = j
  · subst i
    simp [flip]
  · simp [flip, h]

theorem flip_sub (j : Fin 3) (x y : Point 2) : flip j (x - y) = flip j x - flip j y := by
  rw [← flipMatrix_mulVec, Matrix.mulVec_sub, flipMatrix_mulVec, flipMatrix_mulVec]

theorem radius_flip (j : Fin 3) (x : Point 2) : radius (flip j x) = radius x := by
  rw [← flipMatrix_mulVec]
  exact Stress.Geometry.radius_mulVec (flipMatrix_orthogonal j) x

/-- The reflection as a measure preserving linear map. -/
@[expose] def flipEquiv (j : Fin 3) : Point 2 ≃L[ℝ] Point 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flip j
      invFun := flip j
      left_inv := flip_flip j
      right_inv := flip_flip j
      map_add' := fun x y => by
        rw [← flipMatrix_mulVec, Matrix.mulVec_add, flipMatrix_mulVec, flipMatrix_mulVec]
      map_smul' := fun c x => by
        rw [← flipMatrix_mulVec, Matrix.mulVec_smul, flipMatrix_mulVec]
        rfl }

/-- A test function read at the mirror point. -/
@[expose] def flipTest (j : Fin 3) (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (flipEquiv j) f

theorem flipTest_apply (j : Fin 3) (f : RealTest) (x : Point 2) : flipTest j f x = f (flip j x) := rfl

theorem flipTest_compact (j : Fin 3) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(flipTest j f) := hf.comp_homeomorph (flipEquiv j).toHomeomorph

theorem flipTest_support (j : Fin 3) (f : RealTest) :
    tsupport ⇑(flipTest j f) ⊆ flip j ⁻¹' tsupport ⇑f :=
  tsupport_comp_subset_preimage ⇑f (flipEquiv j).continuous

/-- The action of the reflection on square-integrable functions. -/
@[expose] def mirrorSpace (hm : Scaling.FirstZero.RegularLaw μ) (hw : Reconstructs μ M W)
    (j : Fin 3) : Space μ →ₗᵢ[ℝ] Space μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Law.motion_preserving 0 (flipMatrix j) (flipMatrix_orthogonal j) hm hw)

theorem mirror_raw (hm : Scaling.FirstZero.RegularLaw μ) (hw : Reconstructs μ M W) (j : Fin 3)
    (a : Block) : mirrorSpace hm hw j (raw hm.products a) = raw hm.products (a.map (flipTest j)) := by
  have hp := Law.motion_preserving 0 (flipMatrix j) (flipMatrix_orthogonal j) hm hw
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (raw hm.products a) hp,
    hp.quasiMeasurePreserving.ae (Law.product_ae hm.products a.tests),
    Law.product_ae hm.products (a.map (flipTest j)).tests] with ω h₁ h₂ h₃
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  refine Finset.prod_congr rfl fun k _ => congrArg ω (SchwartzMap.ext fun y => ?_)
  change Law.pull 0 (flipMatrix j)ᵀ _ (componentTest (N := 2) (a.l k) (a.f k)) y =
    componentTest (N := 2) (a.l k) (flipTest j (a.f k)) y
  rw [Law.pull_apply, sub_zero, add_zero, flipMatrix_symm, flipMatrix_mulVec]
  rfl

theorem mirror_within {U : Set (Point 2)} {a : Block} (ha : Within U a) :
    Within (flip j ⁻¹' U) (a.map (flipTest j)) := fun k =>
  ⟨flipTest_compact j (ha k).1, (flipTest_support j (a.f k)).trans (Set.preimage_mono (ha k).2)⟩

/-- The reflection moves a function of a region to the mirror region. -/
theorem mirror_region (hm : Scaling.FirstZero.RegularLaw μ) (hw : Reconstructs μ M W) (j : Fin 3)
    {U : Set (Point 2)} {F : Space μ} (hF : F ∈ regionSpace hm.products U) :
    mirrorSpace hm hw j F ∈ regionSpace hm.products (flip j ⁻¹' U) := by
  refine map_mem_closure (mirrorSpace hm hw j).continuous hF fun G hG => ?_
  have hle : (Submodule.span ℝ {P | ∃ a : Block, Within U a ∧ P = raw hm.products a}).map
      (mirrorSpace hm hw j).toLinearMap ≤
      Submodule.span ℝ {P | ∃ a : Block, Within (flip j ⁻¹' U) a ∧ P = raw hm.products a} := by
    rw [Submodule.map_span_le]
    rintro P ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨_, mirror_within ha, mirror_raw hm hw j a⟩
  exact hle ⟨G, hG, rfl⟩

/-- Two bounded functionals on a region agree if they agree on separated products. -/
theorem region_ext (hm : HasProducts μ) (h : RepresentsCompactMoments μ K) {U : Set (Point 2)}
    (hU : IsOpen U) {L L' : Space μ → ℝ} {B : ℝ}
    (hadd : ∀ F ∈ regionSpace hm U, ∀ G ∈ regionSpace hm U, L (F + G) = L F + L G)
    (hadd' : ∀ F ∈ regionSpace hm U, ∀ G ∈ regionSpace hm U, L' (F + G) = L' F + L' G)
    (hsmul : ∀ c : ℝ, ∀ F ∈ regionSpace hm U, L (c • F) = c * L F)
    (hsmul' : ∀ c : ℝ, ∀ F ∈ regionSpace hm U, L' (c • F) = c * L' F)
    (hb : ∀ F ∈ regionSpace hm U, |L F| ≤ B * ‖F‖) (hb' : ∀ F ∈ regionSpace hm U, |L' F| ≤ B * ‖F‖)
    (he : ∀ a : Block, Within U a → Apart a → L (raw hm a) = L' (raw hm a)) :
    ∀ F ∈ regionSpace hm U, L F = L' F := by
  have hspan : ∀ G ∈ Submodule.span ℝ {P | ∃ a : Block, Within U a ∧ Apart a ∧ P = raw hm a},
      G ∈ regionSpace hm U ∧ L G = L' G := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨a, ha, hd, rfl⟩ := hG
      exact ⟨raw_mem hm ha, he a ha hd⟩
    | zero =>
      have h₁ := hsmul 0 0 (Submodule.zero_mem _)
      have h₂ := hsmul' 0 0 (Submodule.zero_mem _)
      rw [zero_smul, zero_mul] at h₁ h₂
      exact ⟨Submodule.zero_mem _, h₁.trans h₂.symm⟩
    | add G H _ _ hG hH =>
      exact ⟨Submodule.add_mem _ hG.1 hH.1, by
        rw [hadd _ hG.1 _ hH.1, hadd' _ hG.1 _ hH.1, hG.2, hH.2]⟩
    | smul c G _ hG =>
      exact ⟨Submodule.smul_mem _ c hG.1, by rw [hsmul c _ hG.1, hsmul' c _ hG.1, hG.2]⟩
  intro F hF
  have hF' := hF
  rw [regionSpace_eq_apart hm h hU] at hF'
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hF'
  have hlimit {Q : Space μ → ℝ}
      (ha : ∀ F ∈ regionSpace hm U, ∀ G ∈ regionSpace hm U, Q (F + G) = Q F + Q G)
      (hQ : ∀ F ∈ regionSpace hm U, |Q F| ≤ B * ‖F‖) :
      Tendsto (fun k => Q (g k)) atTop (𝓝 (Q F)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hn := (hlim.sub (tendsto_const_nhds (x := F))).norm.const_mul B
    rw [sub_self, norm_zero, mul_zero] at hn
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hn
    have hmem := Submodule.sub_mem _ (hspan _ (hg k)).1 hF
    have hs := ha _ hmem _ hF
    rw [sub_add_cancel] at hs
    rw [Real.norm_eq_abs, hs, add_sub_cancel_right]
    exact hQ _ hmem
  exact tendsto_nhds_unique (hlimit hadd hb) ((hlimit hadd' hb').congr fun k =>
    (hspan _ (hg k)).2.symm)

theorem flip_preserving (j : Fin 3) :
    MeasurePreserving (flip j) (volume : Measure (Point 2)) volume := by
  have h₀ := volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ => ℝ)
    (f := fun i t => if i = j then -t else t) (fun i => by
      by_cases h : i = j
      · simp only [h, ite_true]
        exact Measure.measurePreserving_neg volume
      · simp only [h, ite_false]
        exact MeasurePreserving.id volume)
  have he : flip j = fun (x : Point 2) i => if i = j then -x i else x i := by
    funext x i
    by_cases h : i = j
    · subst i
      simp [flip]
    · simp [flip, h]
  rw [he]
  exact h₀

theorem integral_flip_point (j : Fin 3) (F : Point 2 → ℝ) : (∫ x, F (flip j x)) = ∫ x, F x := by
  let E : Point 2 ≃ᵐ Point 2 := (flipEquiv j).toHomeomorph.toMeasurableEquiv
  have h₂ : MeasurePreserving E volume volume := flip_preserving j
  exact h₂.integral_comp' F

private theorem integral_flip (j : Fin 3) (F : Config 2 n → ℝ) :
    (∫ y : Config 2 n, F (flip j ∘ y)) = ∫ y, F y := by
  let E : Config 2 n ≃ᵐ Config 2 n :=
    MeasurableEquiv.piCongrRight fun _ => (flipEquiv j).toHomeomorph.toMeasurableEquiv
  have h₂ : MeasurePreserving E volume volume := volume_preserving_pi fun _ => flip_preserving j
  exact h₂.integral_comp' F

/-- The mirrored reading differs only by the sign of the component. -/
theorem value_mirror (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {D : VectorKernel}
    {v : Fin 3 → Magnetic K Δ} (hD : Neutral K Δ D v) (i j : Fin 3) {U : Set (Point 2)}
    (hU : IsOpen U) {F : Space μ} {r : Spacing} {x : Point 2}
    (hF : F ∈ regionSpace (Window.regular hν hS h).products U) (hx : x ∈ clear U r) :
    value K (Window.regular hν hS h).products Δ (v i) r
        (mirrorSpace (Window.regular hν hS h) h.reconstruction j F) (flip j x) =
      (if i = j then -1 else 1) * value K (Window.regular hν hS h).products Δ (v i) r F x := by
  let hm := Window.regular hν hS h
  let Θ := mirrorSpace hm h.reconstruction j
  let s : ℝ := if i = j then -1 else 1
  have hs : |s| = 1 := by by_cases hij : i = j <;> simp [s, hij]
  have hx' : flip j x ∈ clear (flip j ⁻¹' U) r := by
    intro y hy
    have h₁ := hx (flip j y) hy
    change r.val < radius (y - flip j x)
    change r.val < radius (flip j y - x) at h₁
    rwa [← radius_flip j, flip_sub, flip_flip]
  have hout {G : Space μ} (hG : G ∈ regionSpace hm.products U) :=
    mem_outer hm.products Δ hG hx
  have hout' {G : Space μ} (hG : G ∈ regionSpace hm.products U) :=
    mem_outer hm.products Δ (mirror_region hm h.reconstruction j hG) hx'
  refine region_ext (B := (r.val ^ 2)⁻¹ * ‖v i‖) hm.products h.moments hU
    (L := fun G => value K hm.products Δ (v i) r (Θ G) (flip j x))
    (L' := fun G => s * value K hm.products Δ (v i) r G x)
    (fun G hG H hH => ?_) (fun G hG H hH => ?_) (fun c G hG => ?_) (fun c G hG => ?_)
    (fun G _ => ?_) (fun G _ => ?_) (fun a ha hd => ?_) F hF
  · rw [map_add]
    exact value_add hm.products (v i) (hout' hG) (hout' hH)
  · rw [value_add hm.products (v i) (hout hG) (hout hH), mul_add]
  · rw [map_smul]
    exact value_smul hm.products (v i) c (hout' hG)
  · rw [value_smul hm.products (v i) c (hout hG), mul_left_comm]
  · refine (value_bound hν hS h hm.products (v i) r _ _).trans_eq ?_
    rw [Θ.norm_map, mul_assoc]
  · rw [abs_mul, hs, one_mul]
    exact (value_bound hν hS h hm.products (v i) r _ _).trans_eq (mul_assoc _ _ _).symm
  · have hd' : Apart (a.map (flipTest j)) := fun k l hkl => Set.disjoint_left.mpr fun y hk hl =>
      Set.disjoint_left.mp (hd hkl) (flipTest_support j (a.f k) hk) (flipTest_support j (a.f l) hl)
    rw [value_eq hm.products (v i) (hout' (raw_mem hm.products ha)),
      value_eq hm.products (v i) (hout (raw_mem hm.products ha)),
      reading_apart hν hS h hm.products hD i ((mirror_within ha).mono fun y hy => hx' y hy) hd' _
        (mirror_raw hm h.reconstruction j a),
      reading_apart hν hS h hm.products hD i (ha.mono fun y hy => hx y hy) hd _ rfl]
    change (∫ y : Config 2 a.n, mass (fun k => flipTest j (a.f k)) y * D i a.n a.l (flip j x) y) = _
    rw [← integral_flip j, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hmass : mass (fun k => flipTest j (a.f k)) (flip j ∘ y) = mass a.f y := by
      simp only [mass, flipTest_apply, Function.comp_apply, flip_flip]
    dsimp only
    rw [hmass]
    by_cases h0 : mass a.f y = 0
    · rw [h0]
      simp
    · rw [hD.mirror i j a.n a.l x y (free_of_support ha hd hx (mass_support h0))]
      exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
