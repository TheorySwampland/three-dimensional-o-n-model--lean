module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Definition
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The product chart straightens small motions. Its conjugation formula
preserves joint smoothness under every time translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Radial (Strong moved smooth near)
open Real (exp log)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {x y : H} {s t r b : ℝ}

def factor (g q : Parameter) := 1 - g.2.2 * q.1

def product (g q : Parameter) : Parameter :=
  (g.1 + exp g.2.1 * (q.1 / factor g q),
   g.2.1 + -2 * log (factor g q) + q.2.1,
   exp q.2.1 * (g.2.2 / factor g q) + q.2.2)

theorem product_zero (g : Parameter) : product g 0 = g := by
  simp [product,factor]

theorem zero_product (q : Parameter) : product 0 q = q := by
  simp [product,factor]

theorem product_smooth {g q : Parameter} (hd : 0 < factor g q) :
    ContDiffAt ℝ ∞ (fun z : Parameter × Parameter => product z.1 z.2) (g,q) := by
  unfold product factor
  fun_prop (disch := exact hd.ne')

namespace Relations

variable (h : Relations U V l)
include h

theorem down_right (k u : ℝ) :
    opposite U V k * l u = l u * opposite U V (exp u*k) := by
  rw [h.down,← mul_assoc (exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem multiply {g q : Parameter} (hd : 0 < factor g q) :
    transport U V l g * transport U V l q = transport U V l (product g q) := by
  let d := factor g q
  let b := -2 * log d
  calc
    _ = U g.1 * (l g.2.1 * (opposite U V g.2.2 * U q.1)) * l q.2.1 *
        opposite U V q.2.2 := by simp only [transport,mul_assoc]
    _ = U g.1 * (l g.2.1 * U (q.1/d)) * l b * (opposite U V (g.2.2/d) * l q.2.1) *
        opposite U V q.2.2 := by
          rw [h.exchange hd]
          simp only [mul_assoc,b,d,factor]
    _ = _ := by
      rw [h.up,h.down_right,transport,product]
      dsimp only
      rw [h.group.add,l.add,l.add,h.other.add]
      simp only [mul_assoc,b,d]

theorem conjugated (t : ℝ) (g : Parameter) (hd : 0 < factor g (t,0,0)) :
    transport U V l g * U t =
      U t * transport U V l (product (-t,0,0) (product g (t,0,0))) := by
  have ht (u : ℝ) : transport U V l (u,0,0) = U u := by
    simp only [transport,l.zero,h.other.zero,mul_one]
  rw [← h.multiply (g := (-t,0,0)) (by simp [factor]),ht,← h.multiply hd,ht,
    ← mul_assoc,← h.group.add,add_neg_cancel,h.group.zero,one_mul]

end Relations

variable [CompleteSpace H]

theorem smooth_conjugation (V : Motion H) :
    ContDiff ℝ ∞ (fun A : H →L[ℂ] H => V.conjStarAlgEquiv A) := by
  let L := V.conjStarAlgEquiv.toAlgEquiv.toLinearMap
  have h (A) : ‖L A‖ ≤ 1 * ‖A‖ := by rw [one_mul]; exact (Radial.moved_norm (U := fun _ => V) A 0).le
  exact ((L.mkContinuous 1 h).restrictScalars ℝ).contDiff

theorem smooth_everywhere (hu : Radial.Group U) (h : ContDiffAt ℝ ∞ (moved U A) 0) :
    ContDiff ℝ ∞ (moved U A) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  have he : ContDiffAt ℝ ∞ (fun u : ℝ => u-t) t := by fun_prop
  have h₁ := (smooth_conjugation (U t)).contDiffAt.comp t ((show ContDiffAt ℝ ∞
    (moved U A) (t-t) by rwa [sub_self]).comp (f := fun u => u-t) t he)
  refine h₁.congr_of_eventuallyEq (.of_forall fun u => ?_)
  change moved U A u = moved U (moved U A (u-t)) t
  rw [← hu.moved_add,show t+(u-t) = u by abel]

namespace Relations

variable (h : Relations U V l)
include h

theorem direct (hs : ContDiffAt ℝ ∞ (sweep U V l A) 0) :
    ContDiff ℝ ∞ (moved U A) := by
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (t,(0:ℝ),(0:ℝ))) 0 := by fun_prop
  have he := hs.comp (f := fun t : ℝ => (t,0,0)) 0 hc
  refine smooth_everywhere h.group (he.congr_of_eventuallyEq (.of_forall fun t => ?_))
  change moved U A t = sweep U V l A (t,0,0)
  rw [sweep_eq]
  simp only [transport,l.zero,h.other.zero,mul_one,moved]

theorem inverse (hs : ContDiffAt ℝ ∞ (sweep U V l A) 0) :
    ContDiff ℝ ∞ (moved U (V.conjStarAlgEquiv A)) := by
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => ((0:ℝ),(0:ℝ),t)) 0 := by fun_prop
  have he := (smooth_conjugation V).contDiffAt.comp 0 (hs.comp (f := fun t : ℝ => (0,0,t)) 0 hc)
  refine smooth_everywhere h.group (he.congr_of_eventuallyEq (.of_forall fun t => ?_))
  change (U t * V).conjStarAlgEquiv A = V.conjStarAlgEquiv (sweep U V l A (0,0,t))
  rw [sweep_eq,← h.shift_flip t]
  simp only [transport,h.group.zero,l.zero,one_mul]
  rfl

theorem shifted (hs : ContDiffAt ℝ ∞ (sweep U V l A) 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (sweep U V l (moved U A t)) 0 := by
  let f (g : Parameter) := product (-t,0,0) (product g (t,0,0))
  have hz : f 0 = 0 := by simp [f,product,factor]
  have h₁ : ContDiffAt ℝ ∞ (fun g : Parameter => product g (t,0,0)) 0 :=
    (product_smooth (g := 0) (q := (t,0,0)) (by simp [factor])).comp
      (f := fun g => (g,(t,0,0))) 0
      (contDiffAt_id.prodMk contDiffAt_const)
  have h₂ : ContDiffAt ℝ ∞ f 0 :=
    (product_smooth (g := (-t,0,0)) (q := product 0 (t,0,0)) (by simp [factor])).comp
      (f := fun g => ((-t,0,0),product g (t,0,0))) 0
      (contDiffAt_const.prodMk h₁)
  have h₃ := (smooth_conjugation (U t)).contDiffAt.comp 0
    ((show ContDiffAt ℝ ∞ (sweep U V l A) (f 0) by rwa [hz]).comp 0 h₂)
  refine h₃.congr_of_eventuallyEq ?_
  have hd : ∀ᶠ g in 𝓝 (0:Parameter), 0 < factor g (t,0,0) :=
    (show Continuous (fun g => factor g (t,0,0)) by unfold factor; fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp [factor]))
  filter_upwards [hd] with g hg
  change sweep U V l (moved U A t) g = (U t).conjStarAlgEquiv (sweep U V l A (f g))
  rw [sweep_eq,sweep_eq]
  change (transport U V l g * U t).conjStarAlgEquiv A =
    (U t * transport U V l (f g)).conjStarAlgEquiv A
  rw [h.conjugated t g hg]

end Relations

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
