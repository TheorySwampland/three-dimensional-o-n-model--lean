module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Average

/-! An arbitrary permutation of the auxiliary pair preserving its product law transports the conditional exchange estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Finset WordJet
open Magnetic.Word.Cross (Push Reads)
open scoped Classical

variable {Ω Ξ B I J : Type} [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J]
    {q : Ω → ℝ} {r : Ξ → ℝ} {b : Ω → B} {σ : Ω → Ω → Ω} {δ : ℝ}

open WordJet.Shield (mix total twin mass)
namespace Kernel
variable (F : Kernel Ω I)

def flip (σ : Ω → Ω → Ω) (e : I × I ≃ I × I) (x y : Ω × I) :=
  (σ x.1 y.1,(e (x.2,y.2)).1)

theorem exchange (e : I × I ≃ I × I) (he : ∀ i j, (e (i,j)).2 = (e (j,i)).1)
    (hv : ∀ x y, b x = b y → ∀ i j, F.mass x i * F.mass y j =
      F.mass (σ x y) (e (i,j)).1 * F.mass (σ y x) (e (i,j)).2)
    (h : mix univ q b σ δ) :
    mix univ (F.law q) (b ∘ Prod.fst) (flip σ e) δ := by
  intro T hT G hG
  rw [F.total_eq,F.total_eq]
  have hx := h T hT (F.mean G) (F.bound hG)
  refine le_trans (le_of_eq ?_) hx
  congr 2
  refine Shield.total_congr fun x _ y _ hxy => ?_
  let H (a : I × I) :=
    F.mass (σ x y) a.1 * F.mass (σ y x) a.2 * G (σ x y,a.1) (σ y x,a.2)
  have hh := Equiv.sum_comp e H
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [flip,H,hv x y hxy i j,he i j]

end Kernel

def exchange (I J : Type) : (I × J) × (I × J) ≃ (I × J) × (I × J) where
  toFun x := ((x.2.1,x.1.2),(x.1.1,x.2.2))
  invFun x := ((x.2.1,x.1.2),(x.1.1,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem extend (F : Kernel Ω I) (G : Kernel Ω J)
    (hf : ∀ x y, b x = b y → F.mass (σ x y) = F.mass y)
    (hg : ∀ x y, b x = b y → G.mass (σ x y) = G.mass x)
    (h : mix univ q b σ δ) :
    mix univ ((F.pair G).law q) (b ∘ Prod.fst)
      (Kernel.flip σ (exchange I J)) δ := by
  refine (F.pair G).exchange (exchange I J) (fun _ _ => rfl) ?_ h
  intro x y hxy i j
  change F.mass x i.1 * G.mass x i.2 * (F.mass y j.1 * G.mass y j.2) =
    F.mass (σ x y) j.1 * G.mass (σ x y) i.2 * (F.mass (σ y x) i.1 * G.mass (σ y x) j.2)
  rw [hf x y hxy,hg x y hxy,hf y x hxy.symm,hg y x hxy.symm]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
