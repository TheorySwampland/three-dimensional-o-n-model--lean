module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal
import Mathlib.Tactic.Ring

/-! Operators commuting with the readings compress to operators that
commute with every restriction to an event of the conditional records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index)
open Scaling.Equator.Contact.Outer.Multiply
open Product (Code cut cut_ae)
open scoped InnerProductSpace

theorem projection_commute {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (R : Submodule ℂ K) [R.HasOrthogonalProjection] {A : K →L[ℂ] K} (hA : IsSelfAdjoint A)
    (hR : ∀ x ∈ R, A x ∈ R) : Commute R.starProjection A := by
  apply ContinuousLinearMap.ext
  intro x
  change R.starProjection (A x) = A (R.starProjection x)
  refine Submodule.eq_starProjection_of_mem_orthogonal (hR _ (R.starProjection_apply_mem x)) ?_
  rw [← map_sub]
  refine (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left,hA.adjoint_eq]
  exact (Submodule.mem_orthogonal _ _).mp (R.sub_starProjection_mem_orthogonal x) _ (hR y hy)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2} {V : Ultrafilter Index}
    {X Y : Set ℂ} {hd : Disjoint X Y}

theorem Word.act_symm {C : Codes μ X Y} (w : Word ρ π G a U C) (s : Set (Code × (Fin 2 → Code)))
    (hs : MeasurableSet s) (x y : (C.chart s hs).space) :
    ⟪w.act s hs x,y⟫_ℂ = ⟪x,w.act s hs y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [w.act_ae s hs x,w.act_ae s hs y] with z hx hy
  rw [hx,hy,RCLike.inner_apply',RCLike.inner_apply',map_mul,pairFun,Complex.conj_ofReal]
  ring

variable (J : Joint ρ π G a U μ V hd)

/-- The compression of an operator to the functions of the codes. -/
def Joint.compress (A : Light.Ultra.Space V Light.Wave.Layer →L[ℂ] Light.Ultra.Space V Light.Wave.Layer) :
    J.q.space →L[ℂ] J.q.space :=
  J.ι.toContinuousLinearMap.adjoint.comp (A.comp J.ι.toContinuousLinearMap)

theorem Joint.compress_inner (A : Light.Ultra.Space V Light.Wave.Layer →L[ℂ] Light.Ultra.Space V Light.Wave.Layer)
    (x y : J.q.space) : ⟪x,J.compress A y⟫_ℂ = ⟪J.ι x,A (J.ι y)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

/-- Multiplication by the function of a word. -/
def Joint.multiply (w : Word ρ π G a U J.codes) : J.q.space →L[ℂ] J.q.space :=
  w.act _ (measurableSet_lt measurable_const J.measurable_k)

theorem Joint.multiply_ae (w : Word ρ π G a U J.codes) (x : J.q.space) :
    ⇑(J.multiply w x) =ᵐ[J.q.law] fun z => pairFun w.F w.H z * x z :=
  w.act_ae _ (measurableSet_lt measurable_const J.measurable_k) x

theorem Joint.multiply_symm (w : Word ρ π G a U J.codes) (x y : J.q.space) :
    ⟪J.multiply w x,y⟫_ℂ = ⟪x,J.multiply w y⟫_ℂ :=
  w.act_symm _ (measurableSet_lt measurable_const J.measurable_k) x y

theorem Joint.ι_multiply (w : Word ρ π G a U J.codes) (x : J.q.space) :
    J.ι (J.multiply w x) = Magnetic.op V w.b (Magnetic.op V w.c (J.ι x)) := J.act w x

theorem Joint.compress_act {A : Light.Ultra.Space V Light.Wave.Layer →L[ℂ] Light.Ultra.Space V Light.Wave.Layer}
    (w : Word ρ π G a U J.codes) (hb : Commute A (Magnetic.op V w.b)) (hc : Commute A (Magnetic.op V w.c))
    (x : J.q.space) :
    J.compress A (J.multiply w x) = J.multiply w (J.compress A x) := by
  apply ext_inner_left ℂ
  intro v
  have hb' (u : Light.Ultra.Space V Light.Wave.Layer) :
      A (Magnetic.op V w.b u) = Magnetic.op V w.b (A u) := congrArg (fun T => T u) hb.eq
  have hc' (u : Light.Ultra.Space V Light.Wave.Layer) :
      A (Magnetic.op V w.c u) = Magnetic.op V w.c (A u) := congrArg (fun T => T u) hc.eq
  have hbc (u : Light.Ultra.Space V Light.Wave.Layer) :
      Magnetic.op V w.c (Magnetic.op V w.b u) = Magnetic.op V w.b (Magnetic.op V w.c u) :=
    congrArg (fun T => T u) (Diagonal.op_commute V w.c w.b).eq
  have hsym (b : ℕ → Hole.Reading) (u v : Light.Ultra.Space V Light.Wave.Layer) :
      ⟪u,Magnetic.op V b v⟫_ℂ = ⟪Magnetic.op V b u,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,(Magnetic.op_self V b).adjoint_eq]
  rw [J.compress_inner,J.ι_multiply,hb',hc',hsym,hsym,hbc,← J.ι_multiply,← J.compress_inner]
  exact J.multiply_symm w v _

theorem Joint.compress_cut
    (hword : ∀ {F H : Code × Code → ℝ}, Measurable F → Measurable H → (∀ z, |F z| ≤ 1) →
      (∀ z, |H z| ≤ 1) → ∃ w : Word ρ π G a U J.codes, w.F = F ∧ w.H = H)
    {A : Light.Ultra.Space V Light.Wave.Layer →L[ℂ] Light.Ultra.Space V Light.Wave.Layer}
    (hA : ∀ w : Word ρ π G a U J.codes, Commute A (Magnetic.op V w.b) ∧ Commute A (Magnetic.op V w.c))
    (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s) :
    Commute (J.compress A) (cut J.q.law s hs) := by
  refine J.q.commute_all (J.compress A) (fun i s hs => ?_) s hs
  have hone : ∃ w : Word ρ π G a U J.codes, ∀ z,
      pairFun w.F w.H z = ((fun z : Code × (Fin 2 → Code) => (z.1,z.2 i)) ⁻¹' s).indicator (fun _ => 1) z := by
    fin_cases i
    · obtain ⟨w,hF,hH⟩ := hword (measurable_mark hs) (measurable_mark MeasurableSet.univ) (mark_le s)
        (mark_le Set.univ)
      refine ⟨w,fun z => ?_⟩
      rw [hF,hH]
      by_cases h : (z.1,z.2 0) ∈ s <;> simp [pairFun,mark,h]
    · obtain ⟨w,hF,hH⟩ := hword (measurable_mark MeasurableSet.univ) (measurable_mark hs)
        (mark_le Set.univ) (mark_le s)
      refine ⟨w,fun z => ?_⟩
      rw [hF,hH]
      by_cases h : (z.1,z.2 1) ∈ s <;> simp [pairFun,mark,h]
  obtain ⟨w,hw⟩ := hone
  have he (x : J.q.space) : cut J.q.law _ ((measurable_slot i) hs) x = J.multiply w x := by
    apply Lp.ext
    filter_upwards [cut_ae J.q.law _ ((measurable_slot i) hs) x,J.multiply_ae w x] with z h₁ h₂
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [hw]
    by_cases h : z ∈ (fun z : Code × (Fin 2 → Code) => (z.1,z.2 i)) ⁻¹' s
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,one_mul]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_mul]
  apply ContinuousLinearMap.ext
  intro x
  change J.compress A (cut J.q.law _ _ x) = cut J.q.law _ _ (J.compress A x)
  rw [he,he]
  exact J.compress_act w (hA w).1 (hA w).2 x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
