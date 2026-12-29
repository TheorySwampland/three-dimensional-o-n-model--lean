module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Wedge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Equality
import UniqueCFT.Conformal.Spectrum.Reverse
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith

/-! The spacelike order of the supports makes a real wedge word
self-adjoint on the common domain, with values in the real wedge space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open Margin (wedgeCoordinates)
open Projection (trials)
open Projection.Entire (System)
open Projection.Gevrey (windows)
open UniqueCFT.GNS (WedgeWord rightWedge)
open UniqueCFT.Geometry
open UniqueCFT.Modular (Cyclic localSpace)
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)} {n : ℕ}

theorem wedgeCoordinates_mem_region {x : Point 2} (hx : rightWedge x) :
    wedgeCoordinates x ∈ Wedge.region 0 := by
  change wedgeCoordinates x ∈ Wedge.region (Wedge.const 0)
  rw [Wedge.region_const, Margin.wedgeCoordinates_apply]
  change 0 < x 1 - x 0 ∧ 0 < x 1 + x 0
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  constructor <;> linarith

theorem wedge_word_local (l : Fin n → Fin 2) (u : WedgeWord n) :
    JointField.IsLocalWord (wedgeCoordinates ⁻¹' Wedge.region 0)
      (make l (fun i => JointField.complexify (u.f i))) := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨(u.compact i).comp_left Complex.ofReal_zero, fun x hx =>
    wedgeCoordinates_mem_region (u.first i x (tsupport_comp_subset
      (g := Complex.ofReal) Complex.ofReal_zero (u.f i) hx))⟩

theorem wedgeVector_star (had : ∀ i, A.adjoint i = i) (hl : A.IsLocal)
    (l : Fin n → Fin 2) (u : WedgeWord n) :
    A.vector (A.starWord (make l (fun i => JointField.complexify (u.f i)))) = wedgeVector A l u := by
  let f (i : Fin n) := JointField.complexify (u.f i)
  let w := make l f
  let B (i : Fin n) := A.act (l i) (f i)
  have hconj (i : Fin n) : JointField.conjugate (f i) = f i :=
    SchwartzMap.ext fun x => Complex.conj_ofReal (u.f i x)
  have hstar : A.starWord w = w.reverse := by
    simp only [JointField.starWord, List.map_reverse, w, make, List.map_ofFn, Function.comp_def, had, hconj]
  have hpair : (List.ofFn B).Pairwise Commute := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    change B i * B j = B j * B i
    apply LinearMap.ext
    intro v
    exact hl (l i) (l j) (f i) (f j) (fun x hx y hy =>
      UniqueCFT.GNS.Spectrum.Edge.spacelike_of_right (u.separated i j hij x
        (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (u.f i) hx) y
        (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (u.f j) hy))) v
  have hprod : (List.ofFn B).prod = (List.ofFn B).reverse.prod :=
    (List.reverse_perm (List.ofFn B)).symm.prod_eq' hpair
  have he : w.map (fun a => A.act a.1 a.2) = List.ofFn B := by
    simp only [w, make, List.map_ofFn, B]
    rfl
  change (A.word (A.starWord w) A.vacuum).val = (A.word w A.vacuum).val
  simp only [hstar, JointField.word, List.map_reverse, he, ← hprod]

variable [CompleteSpace E] {W : JointDistribution 2 (Fin 2)}

theorem wedge_mem (S : System A (windows (5/4))) (hl : A.IsLocal)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W) (l : Fin n → Fin 2) (u : WedgeWord n) :
    wedgeVector A l u ∈ localSpace ((MagneticNet.net S).alg (Wedge.region 0)) A.vacuum.val := by
  let G := MagneticNet.ground S hl hw hW
  let M := (MagneticNet.net S).alg (Wedge.region 0)
  let D := wedgeCoordinates ⁻¹' Wedge.region 0
  let w := make l (fun i => JointField.complexify (u.f i))
  have hc : Cyclic M.commutant A.vacuum.val := G.base.2
  have ht : wedgeVector A l u ∈ trials A D := by
    refine ⟨w, wedge_word_local l u, (1/2 : ℂ), ?_⟩
    rw [show A.vector (A.starWord w) = wedgeVector A l u from wedgeVector_star S.adjoint hl l u]
    change wedgeVector A l u =
      (1/2 : ℂ) • wedgeVector A l u + conj (1/2 : ℂ) • wedgeVector A l u
    simp only [map_div₀, map_one, map_ofNat, ← add_smul]
    rw [show (1/2 : ℂ) + 1/2 = 1 by norm_num, one_smul]
  exact (MagneticNet.pulses S _ (Wedge.isOpen_region _)).trial_mem S.adjoint hc ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
