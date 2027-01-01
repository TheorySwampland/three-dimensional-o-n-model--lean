module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Exterior

/-! A retained rim is a function of the old output. Reveal it and then append a deterministic inner observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

variable {D E R : Type} [Fintype D] [Fintype E] [Fintype R]
    {P : Kernel (↥S → A) I} {Y : Kernel (↥S → A) D}
    {G : Kernel ((↥S → A) × D) I} {π : I → D}

def Reveals (P : Kernel (↥S → A) I) (Y : Kernel (↥S → A) D)
    (G : Kernel ((↥S → A) × D) I) (π : I → D) :=
  ∀ x b i, Y.mass x b * G.mass (x,b) i = if π i = b then P.mass x i else 0

namespace Reveals

variable (hP : Reveals P Y G π)
include hP

omit [Fintype A] in
theorem retain_more (v : (↥S → A) → E) :
    Reveals (retain P v) Y (retain G (v ∘ Prod.fst)) (fun i => π i.1) := by
  intro x b i
  change Y.mass x b * (G.mass (x,b) i.1 * (point v).mass x i.2) = _
  rw [← mul_assoc,hP,ite_mul,zero_mul]
  rfl

omit [Fintype A] in
theorem mean (x : ↥S → A) (f : D × I → ℝ) :
    ∑ t, (add Y G).mass x t * f t = ∑ i, P.mass x i * f (π i,i) := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold Reveals at hP
  simp only [add,hP,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

omit [Fintype A] in
theorem post : Post P (add Y G) :=
  post_map (fun i => (π i,i)) fun _ f => hP.mean _ f

omit [Fintype A] in
theorem append (v : (↥S → A) → E) (x : ↥S → A) (f : D × E × I → ℝ) :
    ∑ t, (triple Y ((point v).along Prod.fst) G).mass x t * f t =
      ∑ i, P.mass x i * f (π i,v x,i) := by
  refine Eq.trans ?_ (hP.mean x (fun t => f (t.1,v x,t.2)))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [triple,add,Kernel.pair,Kernel.along,Function.comp_apply,point,ite_mul,
    one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

omit [Fintype A] in
theorem merge (u : (↥S → A) → E) (v : (↥S → A) → J) (w : (↥S → A) → R)
    (g : E → J → R) (he : ∀ x, g (u x) (v x) = w x) :
    Post (triple Y ((point v).along Prod.fst) (retain G (u ∘ Prod.fst))) (retain P w) := by
  apply post_map (fun t => (t.2.2.1,g t.2.2.2 t.2.1))
  intro x f
  rw [(hP.retain_more u).append,retain_sum,retain_sum]
  simp only [he]

end Reveals

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
