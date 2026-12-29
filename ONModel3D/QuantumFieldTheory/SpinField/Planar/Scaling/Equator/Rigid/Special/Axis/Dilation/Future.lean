module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Implementation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Flow
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Flow
import Mathlib.Tactic.Ring

/-! Positive energy of a physical vacuum in every direction of the closed
future cone that is a sum of null directions. The rotations of the net move
the two vertical null axes to all others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Modular.Inclusion (Ground)
open MagneticNet Complex Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {p q : Point}

/-- Translations and rotations of one physical vacuum, with positive energy. -/
structure Space (G : Ground E) (T : Translation E) (R : ℝ → Motion E) : Prop where
  covariant : T.Covariant G.net.alg
  fixed : ∀ p, T.op p G.vacuum = G.vacuum
  spectrum : Null.Spectrum T
  turn : ∀ θ, Shear.Implements G T (rotate θ) (R θ)

/-- Translations along p have a contractive continuation. -/
def Future (T : Translation E) (p : Point) : Prop :=
  ∃ A : TubeAxis E, ∀ s : ℝ, A.act s = T.op (s • p)

omit [CompleteSpace E] in
theorem Future.add (hp : Future T p) (hq : Future T q) : Future T (p + q) := by
  obtain ⟨A,ha⟩ := hp
  obtain ⟨B,hb⟩ := hq
  refine ⟨⟨fun z => (A.act z).comp (B.act z), fun x => A.product (B.upper x)⟩, fun s => ?_⟩
  change (A.act s).comp (B.act s) = _
  rw [ha, hb, smul_add, T.add]
  rfl

omit [CompleteSpace E] in
theorem Future.smul (hp : Future T p) {c : ℝ} (hc : 0 < c) : Future T (c • p) := by
  obtain ⟨A,ha⟩ := hp
  refine ⟨⟨fun z => A.act (c * z), fun x => (A.upper x).scale hc⟩, fun s => ?_⟩
  change A.act (c * s) = _
  rw [← ofReal_mul, ha, smul_smul, mul_comm]

/-- A rotation in the null coordinates. -/
theorem rotate_apply (θ : ℝ) (p : Point) :
    rotate θ p = ofSpaceTime ((p.2.2-p.1)/2)
      ((p.1+p.2.2)/2 * Real.cos θ - p.2.1 * Real.sin θ)
      ((p.1+p.2.2)/2 * Real.sin θ + p.2.1 * Real.cos θ) := by
  conv_lhs => rw [show p = ofSpaceTime ((p.2.2-p.1)/2) ((p.1+p.2.2)/2) p.2.1 by
    unfold ofSpaceTime
    ext <;> ring]
  exact Turn.rotate_ofSpaceTime θ _ _ _

theorem rotate_smul (θ s : ℝ) (p : Point) : rotate θ (s • p) = s • rotate θ p := by
  simp only [rotate_apply, ofSpaceTime, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

namespace Space

variable (h : Space G T R)

include h

theorem future_turn (hp : Future T p) (θ : ℝ) : Future T (rotate θ p) := by
  obtain ⟨A,ha⟩ := hp
  let V := R θ
  let W : E →L[ℂ] E := V.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Z : E →L[ℂ] E := V.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨⟨fun z => Z.comp ((A.act z).comp W), fun x => ?_⟩, fun s => ?_⟩
  · exact ((A.upper (W x)).mono (V.symm.norm_map x).le).map Z (fun y => (V.norm_map y).le)
  · ext x
    change V (A.act s (V.symm x)) = _
    rw [ha, (h.turn θ).translate, rotate_smul]
    exact congrArg (T.op (s • rotate θ p)) (V.apply_symm_apply x)

/-- The future null direction with spatial angle θ, at half unit time. -/
theorem future_null (θ : ℝ) : Future T (rotate θ (0,0,1)) := by
  apply h.future_turn
  obtain ⟨A,ha⟩ := h.spectrum.plus
  exact ⟨A, fun s => by rw [ha]; congr 1; simp⟩

theorem future_minus : Future T (-1,0,0) := by
  obtain ⟨A,ha⟩ := h.spectrum.minus
  exact ⟨A, fun s => by rw [ha]; congr 1; simp⟩

theorem future_time : Future T (-1,0,1) := by
  have hf := h.future_minus.add (by simpa [rotate_apply, ofSpaceTime] using h.future_null 0)
  convert hf using 1
  ext <;> norm_num

end Space

/-- The one-parameter unitary group of translations along p. -/
def along (T : Translation E) (p : Point) : OneParameterUnitaryGroup E where
  U s := T.op (s • p)
  unitary_left s := by
    ext x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    exact (LinearIsometry.mk (T.op (s • p)).toLinearMap
      (fun z => (T.iso (s • p)).norm_map_of_map_zero (map_zero _) z)).inner_map_map x y
  unitary_right s := by
    let L := LinearIsometry.mk (T.op (s • p)).toLinearMap
      (fun z => (T.iso (s • p)).norm_map_of_map_zero (map_zero _) z)
    ext x
    apply ext_inner_left ℂ
    intro y
    have hy : T.op (s • p) (T.op (-(s • p)) y) = y := DFunLike.congr_fun (T.mul_neg _) y
    have hx : T.op (s • p) (T.op (-(s • p)) x) = x := DFunLike.congr_fun (T.mul_neg _) x
    rw [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← hy]
    have h₁ := L.inner_map_map (T.op (-(s • p)) y) ((T.op (s • p)).adjoint x)
    change inner ℂ (T.op (s • p) _) (T.op (s • p) _) = _ at h₁
    rw [h₁, ContinuousLinearMap.adjoint_inner_right, hy]
    rfl
  zero := by rw [zero_smul, T.zero]
  add s t := by rw [add_smul, T.add]; rfl
  continuous x := by
    rw [continuous_iff_continuousAt]
    intro s
    have ht : Tendsto (fun t : ℝ => (t - s) • p) (𝓝 s) (𝓝 0) := by
      simpa using ((continuous_id.sub continuous_const).smul continuous_const).tendsto
        (f := fun t : ℝ => (t - s) • p) s
    have he (t : ℝ) : T.op (t • p) x = T.op ((t - s) • p) (T.op (s • p) x) := by
      have hs := DFunLike.congr_fun (T.add ((t-s) • p) (s • p)) x
      rwa [← add_smul, sub_add_cancel] at hs
    exact (T.tendsto_op ht (T.op (s • p) x)).congr fun t => (he t).symm

theorem along_apply (T : Translation E) (p : Point) (s : ℝ) (x : E) :
    (along T p).U s x = T.op (s • p) x := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
