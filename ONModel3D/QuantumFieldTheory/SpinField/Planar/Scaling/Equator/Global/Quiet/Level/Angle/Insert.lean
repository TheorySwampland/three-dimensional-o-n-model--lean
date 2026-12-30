module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Joint

/-! The averaged field behind a heat acts on the joint vectors by prepending
its test. This is decided by the words of letters, where the average may be
moved to the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Critical.Vacuum (moment pairing reverseAdjoint adjointLetter reverseAdjoint_append)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Transfer (letter_total)
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : J.IsRegular) (ha : ∀ i, J.adjoint i = i) (hw : J.Represents W)

omit [CompleteSpace E] in
include hr ha hw in
theorem vector_move (c : JointField.Letter 2 (Fin 2)) (hc : adjointLetter c = c)
    (u v : List (JointField.Letter 2 (Fin 2))) :
    ⟪J.vector (c :: u),J.vector v⟫_ℂ = ⟪J.vector u,J.vector (c :: v)⟫_ℂ := by
  rw [← Projection.Reeh.pairing_vector hr ha hw,← Projection.Reeh.pairing_vector hr ha hw,pairing,pairing]
  refine congrArg (moment W) ?_
  rw [show c :: u = [c] ++ u from rfl,reverseAdjoint_append,List.append_assoc]
  refine congrArg (reverseAdjoint u ++ ·) ?_
  change adjointLetter c :: v = c :: v
  rw [hc]

/-- A self-adjoint letter moves from a word to the front of a joint test. -/
theorem joint_move {m : ℕ} (c : JointField.Letter 2 (Fin 2)) (hc : adjointLetter c = c)
    (u : List (JointField.Letter 2 (Fin 2))) (l : Fin m → Fin 2) (φ : Test 2 m) :
    ⟪J.vector (c :: u),joint hr ha hw l φ⟫_ℂ =
      ⟪J.vector u,joint hr ha hw (Fin.cons c.1 l : Fin (m+1) → Fin 2) (c.2.prependField φ)⟫_ℂ := by
  let S := (innerSL ℂ (J.vector (c :: u))).comp (joint hr ha hw l)
  let T := ((innerSL ℂ (J.vector u)).comp (joint hr ha hw (Fin.cons c.1 l : Fin (m+1) → Fin 2))).comp
    (SchwartzMap.prependFieldCLMRight c.2)
  refine DFunLike.congr_fun (show S = T from joint_ext fun f => ?_) φ
  change ⟪J.vector (c :: u),joint hr ha hw l (SchwartzMap.productTensor f)⟫_ℂ =
    ⟪J.vector u,joint hr ha hw _ (c.2.prependField (SchwartzMap.productTensor f))⟫_ℂ
  have he : c.2.prependField (SchwartzMap.productTensor f) =
      SchwartzMap.productTensor (Fin.cons c.2 f : Fin (m+1) → Critical.Vacuum.Window 2) := by
    apply SchwartzMap.ext
    intro x
    rw [SchwartzMap.prependField_apply,SchwartzMap.productTensor_succ,Fin.cons_zero]
    rfl
  rw [he,joint_product,joint_product,JointField.wordVector,JointField.wordVector,
    vector_move hr ha hw c hc,List.ofFn_succ]
  rfl

end Adjoint

theorem Mark.adjoint_entry {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (b : Mark hm) : adjointLetter b.entry = b.entry :=
  Prod.ext rfl (SchwartzMap.ext fun x => Complex.conj_ofReal (b.test x))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)}

local notation "C" => Margin.clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ in
/-- The averaged field prepends its test to a vector behind the heat. -/
theorem heated_joint (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (T : Traces hM.1) (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry))))) (b : Mark hM.1) {s : ℝ} (hs : 0 < s)
    {F : space Q →L[ℂ] space Q}
    (hF : ∀ x, Tendsto (fun n => b.op (level_pos n) (C (s*Complex.I) x)) atTop (𝓝 (F x)))
    {m : ℕ} (l : Fin m → Fin 2) (φ : Test 2 m) {y : space Q}
    (hy : C (s*Complex.I) y = I (joint hr had hw l φ)) :
    average H b.temporal_smooth.continuous b.temporal_compact F y =
      I (joint hr had hw (Fin.cons b.color l : Fin (m+1) → Fin 2) (b.entry.2.prependField φ)) := by
  obtain ⟨e,hx⟩ := MagneticNet.magnetic_surjective r hν hS ha hl hn hu hv ht he hp hQ hM T hr had hw I hI
    (average H b.temporal_smooth.continuous b.temporal_compact F y)
  rw [← hx]
  refine congrArg I ?_
  have hz (u : List Letter) : ⟪A.vector (u.map Letter.entry),e⟫_ℂ =
      ⟪A.vector (u.map Letter.entry),joint hr had hw (Fin.cons b.color l : Fin (m+1) → Fin 2)
        (b.entry.2.prependField φ)⟫_ℂ := by
    have h₁ := (tendsto_const_nhds (x := I (A.vector (u.map Letter.entry)))).inner (𝕜 := ℂ)
      (pulse_heated r hν hS ha hl hn hu hv ht he hp hQ b hs hF y)
    have h₂ := (pulse_word r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI b u).inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := I (joint hr had hw l φ)))
    rw [← hx,LinearIsometry.inner_map_map] at h₁
    rw [LinearIsometry.inner_map_map,joint_move hr had hw b.entry b.adjoint_entry] at h₂
    refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
    rw [hy]
    have hself := (b.pulse_self H (level_pos n)).star_eq
    rw [ContinuousLinearMap.star_eq_adjoint] at hself
    conv_lhs => rw [← hself]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ).mp ?_)
  exact (letter_total hr had hw hM.2.2.2.1).induction
    (P := fun x => ⟪x,e - joint hr had hw (Fin.cons b.color l : Fin (m+1) → Fin 2)
      (b.entry.2.prependField φ)⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (fun v => by rw [inner_sub_right,hz,sub_self])
    (inner_zero_left _) (fun a b h₁ h₂ => by rw [inner_add_left,h₁,h₂,add_zero])
    (fun c a h₁ => by rw [inner_smul_left,h₁,mul_zero]) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
