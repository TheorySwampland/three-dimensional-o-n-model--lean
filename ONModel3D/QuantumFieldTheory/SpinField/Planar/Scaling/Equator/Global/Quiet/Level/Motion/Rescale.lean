module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Dilation

/-! The magnetic field read at another unit of length. On the same space it
is again a regular realization of the same Wightman distributions, so every
statement about the unit disk holds for disks of any radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection (Inside Pulses leg field)
open FirstZero.Ball (Similar)
open Critical.Interaction
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)} (Δ : ℝ) {r : ℝ} (hr : 0 < r)

/-- Change of unit on complex tests, with the weight of the field. -/
def stretchComplex : SchwartzMap (Point 2) ℂ →L[ℂ] SchwartzMap (Point 2) ℂ :=
  ((r^(Δ-3) : ℝ) : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Point 2 ≃L[ℝ] Point 2)

/-- Change of unit on real tests. -/
def stretch : RealTest →L[ℝ] RealTest :=
  (r^(Δ-3))⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Point 2 ≃L[ℝ] Point 2)

theorem stretchComplex_apply (f : SchwartzMap (Point 2) ℂ) (x : Point 2) :
    stretchComplex Δ hr f x = ((r^(Δ-3) : ℝ) : ℂ)⁻¹ * f (r • x) := rfl

theorem stretch_apply (f : RealTest) (x : Point 2) :
    stretch Δ hr f x = (r^(Δ-3))⁻¹ * f (r • x) := rfl

theorem stretch_complexify (f : RealTest) :
    stretchComplex Δ hr (JointField.complexify f) = JointField.complexify (stretch Δ hr f) := by
  ext x
  change ((r^(Δ-3) : ℝ) : ℂ)⁻¹ * ((f (r • x) : ℝ) : ℂ) = (((r^(Δ-3))⁻¹ * f (r • x) : ℝ) : ℂ)
  push_cast
  rfl

theorem stretch_conjugate (f : SchwartzMap (Point 2) ℂ) :
    stretchComplex Δ hr (JointField.conjugate f) = JointField.conjugate (stretchComplex Δ hr f) := by
  ext x
  change ((r^(Δ-3) : ℝ) : ℂ)⁻¹ * conj (f (r • x)) = conj (((r^(Δ-3) : ℝ) : ℂ)⁻¹ * f (r • x))
  rw [map_mul,map_inv₀,Complex.conj_ofReal]

theorem stretch_undo (f : SchwartzMap (Point 2) ℂ) :
    stretchComplex Δ hr (stretchComplex Δ (inv_pos.mpr hr) f) = f := by
  ext x
  rw [stretchComplex_apply,stretchComplex_apply,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,
    Real.inv_rpow hr.le,Complex.ofReal_inv,inv_inv,inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'

/-- The support is divided by the factor. -/
theorem stretch_inside {D D' : Set (Point 2)} (hD : ∀ x, r • x ∈ D → x ∈ D') {f : RealTest}
    (hf : Inside D f) : Inside D' (stretch Δ hr f) := by
  let e := (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Point 2 ≃L[ℝ] Point 2).toHomeomorph
  have hs : tsupport ⇑(stretch Δ hr f) ⊆ e ⁻¹' tsupport ⇑f := by
    rw [← tsupport_comp_eq_preimage]
    exact tsupport_smul_subset_right (fun _ => (r^(Δ-3))⁻¹) (⇑f ∘ e)
  exact ⟨(hf.1.comp_homeomorph e).smul_left (f := fun _ => (r^(Δ-3))⁻¹),
    fun x hx => hD x (hf.2 (hs hx))⟩

/-- The same field in another unit of length. -/
def rescaled (A : JointField 2 E (Fin 2)) : JointField 2 E (Fin 2) where
  domain := A.domain
  vacuum := A.vacuum
  act i := (A.act i).comp (stretchComplex Δ hr).toLinearMap
  adjoint := A.adjoint

theorem rescaled_leg (a : Fin 2) (f : RealTest) :
    leg (rescaled Δ hr A) a f = leg A a (stretch Δ hr f) := by
  change (A.act a (stretchComplex Δ hr (JointField.complexify f)) A.vacuum).val = _
  rw [stretch_complexify]
  rfl

/-- Local operators of the field are local operators of the rescaled field. -/
theorem rescaled_pulses [CompleteSpace E] {N : VonNeumannAlgebra E} {D D' : Set (Point 2)}
    (hD : ∀ x, r • x ∈ D → x ∈ D') (h : Pulses A N D') : Pulses (rescaled Δ hr A) N D := by
  intro a f hf
  obtain ⟨B,hB,hd⟩ := h a (stretch Δ hr f) (stretch_inside Δ hr hD hf)
  have he (ξ : (rescaled Δ hr A).domain) :
      (field (rescaled Δ hr A) a f ξ).val = (field A a (stretch Δ hr f) ξ).val := by
    change (A.act a (stretchComplex Δ hr (JointField.complexify f)) ξ).val = _
    rw [stretch_complexify]
    rfl
  exact ⟨B,hB,fun ξ => by rw [he]; exact hd ξ⟩

theorem rescaled_word (w : List (JointField.Letter 2 (Fin 2))) :
    (rescaled Δ hr A).vector w = A.vector (w.map fun a => (a.1,stretchComplex Δ hr a.2)) := by
  simp only [JointField.vector,JointField.word,List.map_map]
  rfl

theorem rescaled_value (w : Reading) :
    value (rescaled Δ hr A) w = value A (w.map fun a => (a.1,stretch Δ hr a.2)) := by
  rw [value,rescaled_word,value,letters,letters,List.map_map,List.map_map]
  refine congrArg A.vector (List.map_congr_left fun a _ => Prod.ext rfl ?_)
  exact stretch_complexify Δ hr a.2

theorem rescaled_regular (h : A.IsRegular) : (rescaled Δ hr A).IsRegular where
  unit := h.unit
  dense := h.dense
  cyclic := by
    have he : Set.range (rescaled Δ hr A).vector = Set.range A.vector := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨w,rfl⟩
        exact ⟨_,(rescaled_word Δ hr w).symm⟩
      · rintro _ ⟨w,rfl⟩
        refine ⟨w.map fun a => (a.1,stretchComplex Δ (inv_pos.mpr hr) a.2),?_⟩
        rw [rescaled_word,List.map_map]
        refine congrArg A.vector ((List.map_congr_left fun a _ => ?_).trans (List.map_id w))
        exact Prod.ext rfl (stretch_undo Δ hr a.2)
    rw [he]
    exact h.cyclic
  involutive := h.involutive
  continuous l ξ := (h.continuous l ξ).comp (stretchComplex Δ hr).continuous
  adjoint l f ξ η := by
    refine (h.adjoint l (stretchComplex Δ hr f) ξ η).trans ?_
    rw [← stretch_conjugate]
    rfl

/-- Scale covariant distributions do not see the change of unit. -/
theorem rescaled_represents {M : MomentFamily 2} {K : Kernel 2} {W : JointDistribution 2 (Fin 2)}
    (hw : A.Represents W) (hb : IsJointWickPair M W) (hk : RepresentsSeparated M K)
    (hs : Similar K Δ) : (rescaled Δ hr A).Represents W := by
  intro n l f g hg
  rw [← ConformalFieldTheory.Ward.wightman_dilation hb hk hs l hr g,← smul_eq_mul,← map_smul,
    JointField.wordVector,rescaled_word,List.map_ofFn]
  refine hw n l (fun i => stretchComplex Δ hr (f i)) _ fun x => ?_
  change UniqueCFT.GNS.jointWeight Δ r n * g (r • x) = _
  rw [hg]
  change UniqueCFT.GNS.jointWeight Δ r n * ∏ i, f i (r • x i) = _
  simp only [stretchComplex_apply,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,UniqueCFT.GNS.jointWeight]
  push_cast
  rw [inv_pow]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
