module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Total

/-! The isometry of the magnetic net into the time-zero space is equivariant:
rotating all fields in the Wightman space is the same as rotating the field
of the law. The mixed products of rotated and unrotated traces decide this. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Critical.Vacuum (moment pairing reverseAdjoint)
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Transfer (ImplementsWords letter_total)
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open UniqueCFT.Cap (rotate)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace

private theorem list_get {α β : Type*} (l : List α) (f : α → β) :
    List.ofFn (fun i => f (l.get i)) = l.map f := by
  rw [show (fun i => f (l.get i)) = f ∘ l.get from rfl,← List.map_ofFn,List.ofFn_get]

section Star

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))

theorem product_append (n : ℕ) (u v : List (Mark hm)) :
    product H n (u ++ v) = product H n u * product H n v := by
  rw [product,List.map_append,List.prod_append]
  rfl

theorem product_star (n : ℕ) (w : List (Mark hm)) :
    star (product H n w) = product H n w.reverse := by
  induction w with
  | nil => exact ContinuousLinearMap.adjoint_one
  | cons b w ih =>
    have he : star (product H n (b :: w)) = star (product H n w) * star (b.pulse H (level_pos n)) :=
      ContinuousLinearMap.adjoint_comp _ _
    rw [he,(b.pulse_self H _).star_eq,ih,List.reverse_cons,product_append]
    rfl

theorem reverse_entry (w : List (Mark hm)) :
    reverseAdjoint (w.map Mark.entry) = w.reverse.map Mark.entry := by
  rw [reverseAdjoint,← List.map_reverse,List.map_map]
  apply congrArg (fun f : Mark hm → JointField.Letter 2 (Fin 2) => w.reverse.map f)
  funext b
  exact Prod.ext rfl (SchwartzMap.ext fun x => Complex.conj_ofReal (b.test x))

end Star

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
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W) (T : Traces hM.1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W)

local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

omit [CompleteSpace E] in
include hp hQ in
/-- Two lists of marks have the inner product of their Wightman words. -/
theorem pair_limit (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (u v : List (Mark hM.1)) :
    Tendsto (fun n => ⟪product H n u (vacuum Q),product H n v (vacuum Q)⟫_ℂ) atTop
      (𝓝 ⟪A.vector (u.map Mark.entry),A.vector (v.map Mark.entry)⟫_ℂ) := by
  rw [← Projection.Reeh.pairing_vector hr had hw,pairing,reverse_entry,← List.map_append]
  have h := mark_limit r hν hS ha hl hn hu hv ht he hp hQ hM (u.reverse ++ v).get
    (fun n _ => (n:ℝ)+1) (fun n _ => level_pos n)
    (fun n _ => le_add_of_nonneg_left n.cast_nonneg) (fun _ => level_top)
  have hx (n : ℕ) : List.ofFn (fun i => ((u.reverse ++ v).get i).pulse H (level_pos n)) =
      (u.reverse ++ v).map (fun b => b.pulse H (level_pos n)) :=
    list_get _ fun b : Mark hM.1 => b.pulse H (level_pos n)
  have hy : List.ofFn (fun i => ((u.reverse ++ v).get i).entry) = (u.reverse ++ v).map Mark.entry :=
    list_get _ Mark.entry
  rw [hy] at h
  refine h.congr fun n => ?_
  rw [hx]
  change ⟪vacuum Q,product H n (u.reverse ++ v) (vacuum Q)⟫_ℂ = _
  rw [product_append,← product_star]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

include hp hQ hr had hw in
/-- The rotation of the fields and the rotation of the law agree. -/
theorem sector_turn (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry))))) {θ : ℝ} (h : Keeps Q (turnField θ))
    {R : Motion E} (hR : ImplementsWords A R (rotate θ)) (x : E) : h.act (I x) = I (R x) := by
  have hC (s : ℝ) (hs : 0 < s) (x : space Q) :
      h.act (clock r hν hS ha hl hn hu hv ht he (s*Complex.I) x) =
        clock r hν hS ha hl hn hu hv ht he (s*Complex.I) (h.act x) := by
    rw [clock_heat r hν hS ha hl hn hu hv ht he hs]
    exact h.act_heat hν hS ha hl (turnField_move θ s) x
  have hd := letter_total hr had hw hM.2.2.2.1
  have hsur := MagneticNet.magnetic_surjective r hν hS ha hl hn hu hv ht he hp hQ hM T hr had hw I hI
  let f (w : List Letter) : List (Mark hM.1) := w.map fun b => Mark.ofSlice T b.asWindow
  have hf (w : List Letter) : (f w).map Mark.entry = w.map Letter.entry := by
    simp only [f,List.map_map]
    rfl
  have hlim (w : List Letter) : Tendsto (fun n => product H n (f w) (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))) := by
    refine (hI w).congr fun n => ?_
    rw [← T.productWindow_asWindow,← product_slice]
    simp only [f,List.map_map]
    rfl
  have hword (w : List Letter) : h.act (I (A.vector (w.map Letter.entry))) =
      I (R (A.vector (w.map Letter.entry))) := by
    obtain ⟨y,hy⟩ := hsur (h.act (I (A.vector (w.map Letter.entry))))
    rw [← hy]
    refine congrArg I ?_
    have hz (v : List Letter) : ⟪A.vector (v.map Letter.entry),y⟫_ℂ =
        ⟪A.vector (v.map Letter.entry),R (A.vector (w.map Letter.entry))⟫_ℂ := by
      have h₁ := (hlim v).inner (𝕜 := ℂ) ((h.act.continuous.tendsto _).comp (hlim w))
      have h₂ := pair_limit r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw (f v)
        ((f w).map (Mark.turn h))
      rw [hf,← word_turn h hR,hf] at h₂
      rw [← hy,LinearIsometry.inner_map_map] at h₁
      refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
      rw [Function.comp_apply,act_product h H hC,h.act_vacuum]
    refine sub_eq_zero.mp (hd.induction (P := fun x => ⟪x,y - R (A.vector (w.map Letter.entry))⟫_ℂ = 0)
      (isClosed_eq (by fun_prop) continuous_const) (fun v => by rw [inner_sub_right,hz,sub_self])
      (inner_zero_left _) (fun a b h₁ h₂ => by rw [inner_add_left,h₁,h₂,add_zero])
      (fun c a h₁ => by rw [inner_smul_left,h₁,mul_zero]) _ |> inner_self_eq_zero.mp)
  exact hd.induction (P := fun x => h.act (I x) = I (R x))
    (isClosed_eq (h.act.continuous.comp I.continuous) (I.continuous.comp R.continuous)) hword
    (by simp only [map_zero]) (fun a b h₁ h₂ => by simp only [map_add,h₁,h₂])
    (fun c a h₁ => by simp only [map_smul,h₁]) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
