module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Orbit
public import UniqueCFT.Analysis.Modular.Generation.Family
import UniqueCFT.Analysis.Modular.Analytic.Strong
import UniqueCFT.Analysis.Modular.Gaussian.Morera
import UniqueCFT.Analysis.Modular.Smooth
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Every element of the smooth core of the modular group has an entire
orbit in the operator norm. The vacuum vectors of such orbits are dense. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Complex Filter Set Metric
open UniqueCFT.Modular
open scoped Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

/-- A locally bounded operator family that is entire on every vector is
entire in the operator norm. -/
theorem entire_of_strong {A : ℂ → E →L[ℂ] E} (hA : ∀ x, Differentiable ℂ fun z => A z x)
    (hb : ∀ z, ∃ r > 0, ∃ C : ℝ, ∀ w ∈ ball z r, ‖A w‖ ≤ C) : Differentiable ℂ A := by
  refine differentiable_of_separating (fun x : E => ContinuousLinearMap.apply ℂ E x)
    (fun X Y he => ContinuousLinearMap.ext he) (continuous_iff_continuousAt.mpr fun z => ?_) hA
  obtain ⟨r,hr,C,hC⟩ := hb z
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC z (mem_ball_self hr))
  have hl (w : ℂ) (hw : w ∈ ball z r) : ‖A w - A z‖ ≤ (2*C+1)/r * dist w z := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    by_cases hx : x = 0
    · rw [hx, map_zero, norm_zero, mul_zero]
    have hx' := norm_pos_iff.mpr hx
    have hs := dist_le_div_mul_dist_of_mapsTo_ball (f := fun w => A w x) (c := z) (R₁ := r)
      (R₂ := (2*C+1)*‖x‖) (z := w) (hA x).differentiableOn (fun u hu => ?_) hw
    · rw [dist_eq_norm] at hs
      rw [sub_apply]
      refine hs.trans_eq ?_
      ring
    · rw [mem_closedBall, dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      have h₁ := (A u).le_of_opNorm_le (hC u hu) x
      have h₂ := (A z).le_of_opNorm_le (hC z (mem_ball_self hr)) x
      linarith only [h₁,h₂,hx']
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_of_mem (ball_mem_nhds z hr) hl) ?_)
  have ht : Tendsto (fun w => (2*C+1)/r * dist w z) (𝓝 z) (𝓝 ((2*C+1)/r * dist z z)) :=
    (continuous_const.mul (continuous_id.dist continuous_const)).tendsto z
  rwa [dist_self, mul_zero] at ht

private theorem unique_vacuum (hc : Cyclic M.commutant Ω) {A B : E →L[ℂ] E} (hA : A ∈ M)
    (hB : B ∈ M) (he : A Ω = B Ω) : A = B := by
  refine ContinuousLinearMap.ext fun z => ?_
  refine congrFun (hc.equalizer A.continuous B.continuous (funext fun Y => ?_)) z
  change A (Y.val Ω) = B (Y.val Ω)
  have hY {T : E →L[ℂ] E} (hT : T ∈ M) : T (Y.val Ω) = Y.val (T Ω) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp Y.property T hT) Ω
  rw [hY hA, hY hB, he]

/-- The smooth families of the modular core are entire orbits. -/
theorem orbit_of_smooth {Y : ℂ → E →L[ℂ] E} (hY : SmoothFamily h h' Y) :
    Orbit h h' fun z => Y (-z * I / (2 * Real.pi)) := by
  let φ (z : ℂ) : ℂ := -z * I / (2 * Real.pi)
  have hφ : Differentiable ℂ φ := by
    dsimp only [φ]
    fun_prop
  have hvac : Differentiable ℂ fun z => Y (φ z) Ω := hY.vacuum.comp hφ
  have hb (z : ℂ) : ∃ r > 0, ∃ C : ℝ, ∀ w ∈ ball z r, ‖Y (φ w)‖ ≤ C := by
    have hcomp : IsCompact (φ '' closedBall z 1) := (isCompact_closedBall z 1).image hφ.continuous
    obtain ⟨R,hR⟩ := hcomp.isBounded.exists_norm_le
    have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR _ ⟨z,mem_closedBall_self zero_le_one,rfl⟩)
    obtain ⟨C,hC,hc⟩ := hY.bound R hR₀
    refine ⟨1,one_pos,C * Real.exp (Real.pi * R),fun w hw => ?_⟩
    have hn := hR _ ⟨w,ball_subset_closedBall hw,rfl⟩
    refine (hc _ ((abs_re_le_norm _).trans hn)).trans ?_
    have hi := (abs_im_le_norm (φ w)).trans hn
    gcongr
  have hall (x : E) : Differentiable ℂ fun z => Y (φ z) x := by
    have hl : LocallyBoundedOp fun z => Y (φ z) := fun z => by
      obtain ⟨r,hr,C,hC⟩ := hb z
      exact ⟨max C 1,lt_max_of_lt_right one_pos,
        eventually_of_mem (ball_mem_nhds z hr) fun w hw => (hC w hw).trans (le_max_left _ _)⟩
    refine hl.differentiable h' (fun x hx => ?_) x
    obtain ⟨X,rfl⟩ := hx
    have he : (fun z => Y (φ z) (X.val Ω)) = fun z => X.val (Y (φ z) Ω) := funext fun z =>
      DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp X.property _ (hY.mem (φ z))) Ω
    rw [he]
    exact X.val.differentiable.comp hvac
  have hreal (t : ℝ) : Y (φ t) Ω = motion (standard h h') t (Y 0 Ω) := (hY.orbit t).symm
  refine ⟨entire_of_strong hall hb,fun z => hY.mem _,fun t z => ?_⟩
  have hm : (unitary (standard h h') t).conjStarAlgEquiv (Y (φ z)) ∈ M := by
    have hc : (unitary (standard h h') t).conjStarAlgEquiv (Y (φ z)) ∈
        UniqueCFT.Geometry.Wedge.conjugate (unitary (standard h h') t) M := by
      rw [UniqueCFT.Geometry.Wedge.mem_conjugate, StarAlgEquiv.symm_apply_apply]
      exact hY.mem _
    rwa [automorphism h h' t] at hc
  refine unique_vacuum h' (hY.mem _) hm ?_
  have hs : (unitary (standard h h') t).symm Ω = Ω :=
    (LinearIsometryEquiv.symm_apply_eq _).mpr (unitary_vacuum h h' t).symm
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hs]
  refine congrFun (entire_ext (F := fun z : ℂ => Y (φ (z+t)) Ω)
    (G := fun z => unitary (standard h h') t (Y (φ z) Ω)) (hvac.comp (by fun_prop))
    ((unitary (standard h h') t).toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp hvac)
    fun s => ?_) z
  rw [← ofReal_add, hreal, hreal, add_comm, motion_add]
  rfl

/-- The vacuum vectors of entire orbits are dense. -/
theorem orbit_dense (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    Dense {x : E | ∃ Y, Orbit h h' Y ∧ Y 0 Ω = x} := by
  let D : Submodule ℂ E := {
    carrier := {x : E | ∃ Y, Orbit h h' Y ∧ Y 0 Ω = x}
    zero_mem' := ⟨_,Orbit.const 0,by rw [zero_smul, zero_apply]⟩
    add_mem' := by
      rintro _ _ ⟨Y,hY,rfl⟩ ⟨Z,hZ,rfl⟩
      exact ⟨_,hY.add hZ,add_apply _ _ _⟩
    smul_mem' := by
      rintro c _ ⟨Y,hY,rfl⟩
      exact ⟨_,(Orbit.const c).mul hY,by rw [smul_mul_assoc, one_mul, smul_apply]⟩ }
  have hl : ∀ x ∈ localSpace M Ω, x ∈ D.topologicalClosure := fun x hx => by
    obtain ⟨A,hA,ht⟩ := smoothCore h h' x hx
    refine mem_closure_of_tendsto ht (.of_forall fun n => ⟨_,orbit_of_smooth (hA n),?_⟩)
    simp
  intro x
  refine closure_minimal (s := range fun X : M => X.val Ω) ?_ D.isClosed_topologicalClosure (h x)
  rintro _ ⟨X,rfl⟩
  obtain ⟨h₁,h₂⟩ := split_vacuum X.property Ω
  obtain ⟨y,hy,he⟩ := mem_mulI_iff.mp h₂
  have h₃ : X.val Ω = (1/2 : ℂ) • ((X.val Ω + star X.val Ω) + I • y) := by
    rw [← he]
    module
  dsimp only
  rw [h₃]
  exact D.topologicalClosure.smul_mem _ (D.topologicalClosure.add_mem (hl _ h₁)
    (D.topologicalClosure.smul_mem _ (hl _ hy)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
