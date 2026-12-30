module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Cesaro
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak

/-! A local operator is replaced by a fixed point in the closed convex hull
of its conjugates under the symmetry group. The new operator is in the same
local algebra, commutes with the group and is as close to every fixed target. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge (weak weak_inner)
open UniqueCFT.Geometry.Wedge (Motion mem_conjugate)
open scoped Topology InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}
  {C : Set ℂ} {A : H →L[ℂ] H}

/-- The operators in one local algebra which stay as close to every target
as all the conjugates of a given operator. -/
private def Near (M : Set ℂ → VonNeumannAlgebra H) (j : E →ₗᵢ[ℂ] H) (C : Set ℂ)
    (A B : H →L[ℂ] H) : Prop :=
  B ∈ M C ∧ ‖B‖ ≤ ‖A‖ ∧ ∀ (z y : H) (ε : ℝ),
    (∀ u : stabilizer M j, ‖u.val (A (u.val.symm z)) - y‖ ≤ ε) → ‖B z - y‖ ≤ ε

private theorem near_conjugate (ho : IsOpen C) (hA : A ∈ M C) (u : stabilizer M j) :
    Near M j C A (u.val.conjStarAlgEquiv A) := by
  refine ⟨?_,(StarAlgEquiv.norm_map u.val.conjStarAlgEquiv A).le,fun z y ε h => ?_⟩
  · rw [← (mem_stabilizer.mp u.property).2 C ho]
    exact mem_conjugate.mpr ((u.val.conjStarAlgEquiv.symm_apply_apply A).symm ▸ hA)
  · rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact h u

private theorem near_convex {B₁ B₂ : H →L[ℂ] H} (h₁ : Near M j C A B₁) (h₂ : Near M j C A B₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : Near M j C A (a • B₁ + b • B₂) := by
  refine ⟨?_,?_,fun z y ε h => ?_⟩
  · have hs (c : ℝ) {B : H →L[ℂ] H} (hB : B ∈ M C) : c • B ∈ M C := by
      have he : c • B = (c:ℂ) • B := (Complex.coe_smul c B).symm
      rw [he]
      exact (M C).toStarSubalgebra.smul_mem hB _
    exact add_mem (hs a h₁.1) (hs b h₂.1)
  · have hc := convex_closedBall (0 : H →L[ℂ] H) ‖A‖
    exact mem_closedBall_zero_iff.mp (hc (mem_closedBall_zero_iff.mpr h₁.2.1)
      (mem_closedBall_zero_iff.mpr h₂.2.1) ha hb hab)
  · have hc := convex_closedBall y ε
    have hx := hc (mem_closedBall_iff_norm.mpr (h₁.2.2 z y ε h))
      (mem_closedBall_iff_norm.mpr (h₂.2.2 z y ε h)) ha hb hab
    exact mem_closedBall_iff_norm.mp hx

private theorem hull_near (m : Magnetic Ω M j D) (ho : IsOpen C) (hA : A ∈ M C) {x : H}
    (hx : x ∈ convexHull ℝ (range fun u : stabilizer M j => u.val (A Ω))) :
    ∃ B, Near M j C A B ∧ B Ω = x := by
  have hc : Convex ℝ {x : H | ∃ B, Near M j C A B ∧ B Ω = x} := by
    rintro _ ⟨B₁,h₁,rfl⟩ _ ⟨B₂,h₂,rfl⟩ a b ha hb hab
    exact ⟨_,near_convex h₁ h₂ ha hb hab,rfl⟩
  refine convexHull_min ?_ hc hx
  rintro _ ⟨u,rfl⟩
  refine ⟨_,near_conjugate ho hA u,?_⟩
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show u.val.symm Ω = Ω from u.val.symm_apply_eq.mpr (m.fixed u.property).symm]

private theorem fixed_vector (m : Magnetic Ω M j D) (h : Ambient Ω M) (x : H) :
    ∃ z ∈ closure (convexHull ℝ (range fun u : stabilizer M j => u.val x)),
      ∀ u : stabilizer M j, u.val z = z := by
  let S := range fun u : stabilizer M j => u.val x
  let T (u : stabilizer M j) : H →L[ℝ] H :=
    u.val.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hc : IsCompact (closure (convexHull ℝ S)) :=
    ((m.orbit h x).totallyBounded.subset subset_closure).convexHull.closure.isCompact_of_isClosed
      isClosed_closure
  refine fixed_on hc (convex_convexHull ℝ S).closure
    ⟨x,subset_closure (subset_convexHull ℝ S ⟨1,rfl⟩)⟩ T ?_ ?_
  · intro u
    refine MapsTo.closure ?_ (T u).continuous
    intro y hy
    have hi : T u y ∈ convexHull ℝ (T u '' S) :=
      ((T u).toLinearMap.image_convexHull S).subset ⟨y,hy,rfl⟩
    refine convexHull_mono ?_ hi
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨u*v,rfl⟩
  · intro u v y
    exact congrArg (fun w : Motion H => w y) (m.commutes h u v)

/-- A local operator has an invariant replacement in the same algebra. -/
theorem average (m : Magnetic Ω M j D) (h : Ambient Ω M) (ho : IsOpen C)
    (hb : Bornology.IsBounded C) (hA : A ∈ M C) :
    ∃ B ∈ M C, (∀ (u : stabilizer M j) x, u.val (B x) = B (u.val x)) ∧
      ∀ (z y : H) (ε : ℝ), (∀ u : stabilizer M j, ‖u.val (A (u.val.symm z)) - y‖ ≤ ε) →
        ‖B z - y‖ ≤ ε := by
  obtain ⟨w,hw,hf⟩ := fixed_vector m h (A Ω)
  obtain ⟨p,hp,hl⟩ := mem_closure_iff_seq_limit.mp hw
  choose Z hZ he using fun n => hull_near m ho hA (hp n)
  let W := hyperfilter ℕ
  have hW : Tendsto p W (𝓝 w) := hl.mono_left Nat.hyperfilter_le_atTop
  let B := weak W Z fun n => (hZ n).2.1
  have hB (x y : H) : Tendsto (fun n => ⟪x,Z n y⟫_ℂ) W (𝓝 ⟪x,B y⟫_ℂ) := weak_inner W Z _ x y
  have hΩ : B Ω = w := by
    refine ext_inner_left ℂ fun x => tendsto_nhds_unique (hB x Ω) ?_
    simp only [he]
    exact ((continuous_const.inner continuous_id).tendsto w).comp hW
  have hm : B ∈ M C := by
    rw [← (M C).commutant_commutant]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun T hT => ?_
    ext y
    refine ext_inner_left ℂ fun x => ?_
    change ⟪x,T (B y)⟫_ℂ = ⟪x,B (T y)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left]
    refine tendsto_nhds_unique (hB _ _) ((hB x (T y)).congr fun n => ?_)
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun S : H →L[ℂ] H => ⟪x,S y⟫_ℂ)
      (VonNeumannAlgebra.mem_commutant_iff.mp hT _ (hZ n).1)
  refine ⟨B,hm,fun u x => ?_,fun z y ε hz => ?_⟩
  · have hu : u.val.conjStarAlgEquiv B ∈ M C := by
      rw [← (mem_stabilizer.mp u.property).2 C ho]
      exact mem_conjugate.mpr ((u.val.conjStarAlgEquiv.symm_apply_apply B).symm ▸ hm)
    have hs : u.val.conjStarAlgEquiv B = B := by
      refine h.separating ho hb hu hm ?_
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        show u.val.symm Ω = Ω from u.val.symm_apply_eq.mpr (m.fixed u.property).symm,hΩ,hf]
    have ht := DFunLike.congr_fun hs (u.val x)
    rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,u.val.symm_apply_apply] at ht
  · have hε : 0 ≤ ε := (norm_nonneg _).trans (hz 1)
    have ht : Tendsto (fun n => ⟪B z - y,Z n z - y⟫_ℂ) W (𝓝 ⟪B z - y,B z - y⟫_ℂ) := by
      simp only [inner_sub_right (𝕜 := ℂ) (B z - y)]
      exact (hB _ z).sub_const _
    have hle : ‖⟪B z - y,B z - y⟫_ℂ‖ ≤ ‖B z - y‖ * ε :=
      le_of_tendsto' ht.norm fun n => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hZ n).2.2 z y ε hz) (norm_nonneg _))
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at hle
    by_contra hn
    have hp := hε.trans_lt (not_le.mp hn)
    exact hn (le_of_mul_le_mul_left hle hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
