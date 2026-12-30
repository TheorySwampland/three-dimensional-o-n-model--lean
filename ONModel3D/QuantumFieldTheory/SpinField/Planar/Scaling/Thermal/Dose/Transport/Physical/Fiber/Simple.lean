module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Expansion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Atom.Unique
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sign
import Mathlib.Tactic.Linarith

/-! Within a single component a real bottom vector orthogonal to the positive ground
state vanishes. Indeed the support of its positive part is an invariant cut. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (cut cut_adjoint)
open Thermal.Exclusion.Detection.Mixing (SimpleBottom)

theorem Bottom.orthogonal (h : Heated M D P C K m) {v x : H} {d : ℝ} {e : H →L[ℂ] H}
    (hv : Bottom D P K v d e) (hx : C.act x = x) (hm : e x = x)
    (he : K x = (Real.exp (-d) : ℂ) • x) (ho : (⟪x,v⟫_ℂ).re = 0) : x = 0 := by
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  obtain ⟨f,rfl⟩ := B.E.surjective x
  have hr : ∀ᵐ z ∂B.T.law, (f z).im = 0 := by
    refine real_of_cut fun s hs => ?_
    rw [← B.E.inner_map_map]
    exact inner_fixed (h.real _ ((B.cone _).mpr (cut_positive _ _ _ one_positive))) hx
  obtain ⟨s,hs,ha,hb,hc⟩ := abs_exists hr
  let a := sign s hs f
  have han : ‖a‖ = ‖f‖ := sign_norm _ _ _
  have hown : e (B.E a) = B.E a := by
    have h₁ : Commute (B.flat e) (sign s hs) :=
      (B.flat_cut h.masa.ge hv.mem s hs).sub_right (B.flat_cut h.masa.ge hv.mem _ hs.compl)
    have h₂ : B.flat e f = f := B.E.injective (by rw [B.flat_apply, hm])
    rw [← B.flat_apply]
    exact congrArg B.E ((DFunLike.congr_fun h₁.eq f).trans (congrArg (sign s hs) h₂))
  have hK := B.flat_keeps.mpr h.keeps
  have hKs : (B.flat K).adjoint = B.flat K := by rw [B.flat_adjoint,h.adjoint]
  have h₁ : B.flat K f = (Real.exp (-d) : ℂ) • f := B.E.injective (by rw [B.flat_apply,he,map_smul])
  have h₂ : ‖B.flat K a‖ ≤ Real.exp (-d) * ‖a‖ := by
    have hn := hv.bound (B.E a)
    rwa [hown,← B.flat_apply,B.E.norm_map,B.E.norm_map] at hn
  have h₃ := abs_eigen hK hKs (Real.exp_pos _).le h₁ han h₂ hb hc
  have h₄ : B.flat K (a + f) = (Real.exp (-d) : ℂ) • (a + f) := by rw [map_add,h₁,h₃,smul_add]
  let t := support (a + f)
  let ht := support_measurable (a + f)
  let q := B.E.conjStarAlgEquiv (cut B.T.law t ht)
  have hq : B.flat q = cut B.T.law t ht := B.flat_back _
  have hq' : q.adjoint = q := by
    refine B.E.conjStarAlgEquiv.symm.injective ?_
    change B.flat q.adjoint = B.flat q
    rw [← B.flat_adjoint,hq,cut_adjoint]
  have hqK : Commute q K := B.flat_commute.mp (by rw [hq]; exact support_commute hK hKs hb h₄)
  have hqv := hv.atom q (B.cuts t ht) (by
    change B.E.conjStarAlgEquiv _ * B.E.conjStarAlgEquiv _ = B.E.conjStarAlgEquiv _
    rw [← map_mul,(cut_split _ _).1]) hq' hqK
  have ha₀ : (⟪B.E a,v⟫_ℂ).re = 0 := by
    rcases hqv with hfix|hkill
    · have hd : q (B.E a - B.E f) = 0 := by
        rw [← map_sub,← B.flat_apply,hq,cut_of_orthogonal hb hc (halves_orthogonal han),map_zero]
      have h₅ := q.adjoint_inner_left v (B.E a - B.E f)
      rw [hq',hd,hfix,inner_zero_left,inner_sub_left] at h₅
      have h₆ := congrArg Complex.re h₅
      rw [Complex.sub_re,ho,sub_zero,Complex.zero_re] at h₆
      exact h₆.symm
    · have hd : q (B.E a + B.E f) = B.E a + B.E f := by
        rw [← map_add,← B.flat_apply,hq,cut_support hb]
      have h₅ := q.adjoint_inner_left v (B.E a + B.E f)
      rw [hq',hd,hkill,inner_zero_right,inner_add_left] at h₅
      have h₆ := congrArg Complex.re h₅
      rw [Complex.add_re,ho,add_zero,Complex.zero_re] at h₆
      exact h₆
  have ha' : e (B.E a) = 0 := by
    by_contra hne
    have hp := hv.strict _ ((B.cone _).mpr ha) hne
    rw [hown,ha₀] at hp
    exact lt_irrefl _ hp
  rw [hown] at ha'
  apply norm_eq_zero.mp
  rw [B.E.norm_map,← han,← B.E.norm_map,ha',norm_zero]

variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

/-- The ground level inside one charge has dimension one. -/
theorem fiber_simple (χ : (F).Charge) : SimpleBottom F χ := by
  intro x hx hm
  let v := (F).ground χ
  let b := ⟪x,v⟫_ℝ
  let z := x - b • v
  have hz : z ∈ level (F).heat ((F).bottom χ) :=
    (level _ _).sub_mem hx ((level _ _).smul_mem _ ((F).eigen χ))
  have hp : (F).project χ z = z := by
    unfold z v
    rw [map_sub,map_smul,hm,(F).own]
  have ho : ⟪z,v⟫_ℝ = 0 := by
    unfold z
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ‖v‖ = 1 from (F).unit χ,one_pow,mul_one]
    exact sub_self _
  refine ⟨b,sub_eq_zero.mp (value_injective h I hI ?_)⟩
  rw [value_zero]
  refine (value_bottom h I hI χ).orthogonal h (value_real h I hI z) ?_ ?_ ?_
  · rw [← value_project,hp]
  · have hheat : (F).heat z = Real.exp (-((F).bottom χ)) • z := Module.End.mem_eigenspace_iff.mp hz
    rw [← value_heat,hheat,value_smul]
  · rw [← value_inner]
    exact ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
