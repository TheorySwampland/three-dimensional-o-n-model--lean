module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Step

/-! Place both finite endpoint patterns in the reading chart. The derivative of the dual matrix enters the separate inverse term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x y : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

variable [Fintype κ]

structure Agreement (z w : Atlas.Space) (a : J) (L H P : Space J →ₗ[J] J)
    (C C' : Matrix κ κ J) : Prop where
  ordinary : Compatible L (induced L z w) z w
  active : Compatible H (a • induced P z w) z w
  dual : ∀ i j, C i j = a * C' i j

theorem combine {p r : Template (Space J) J κ} (hf : ∀ i, Carries z w (p.front i) (r.front i))
    {m n : κ → κ → J} {g f : κ → Space J →ₗ[J] J}
    (he : ∀ i j, m i j * g j h = a * (n i j * f j t)) :
    Carries z w (p.combine m g h) (a • r.combine n f t) := by
  change Carries z w (∑ i, (∑ j, m i j * g j h) • p.front i)
    (a • ∑ i, (∑ j, n i j * f j t) • r.front i)
  rw [Finset.smul_sum]
  refine Carries.sum fun i _ => ?_
  rw [smul_smul,mul_sum]
  simp only [he]
  exact (hf i).smul _

variable [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    {C C' : Matrix κ κ J}

def screen (L H : Space J →ₗ[J] J) (C : Matrix κ κ J)
    (u z : Atlas.Space) (q : Sphere) : Template (Space J) J κ where
  front i := lift J u z (b.front J q i)
  rear i := L.comp (LinearMap.mul J _ (lift J u z (b.rear J q i)))
  moved i := H.comp (LinearMap.mul J _ (lift J u z (b.rear J q i)))
  dual := Book.entry D
  correction := C

theorem screen_step (h₀ : Agreement z w a L H P C C') {q : Sphere}
    (hf : ∀ i, Carries z w (lift J u z (b.front J q i)) (lift J u w (b.front J q i)))
    (hr : ∀ i, Carries z w (lift J u z (b.rear J q i)) (lift J u w (b.rear J q i))) :
    Step z w a (screen b D L H C u z q).wall (screen b D L P C' u w q).wall := by
  let p := screen b D L H C u z q
  let r := screen b D L P C' u w q
  have hv : ∀ i, Carries z w (p.front i) (r.front i) := hf
  have main {s t : Space J} {e : J} (hx : Carries z w s (e • t)) :
      Carries z w (p.wall.erase s) (e • r.wall.erase t) := by
    rw [p.erase_apply,r.erase_apply,smul_sub]
    refine hx.sub (combine hv (m := p.dual) (n := r.dual)
      (g := p.rear) (f := r.rear) (h := s) (t := t) ?_)
    intro i j
    change Book.entry D i j * L (lift J u z (b.rear J q j) * s) =
      e * (Book.entry D i j * L (lift J u w (b.rear J q j) * t))
    rw [((hr j).mul hx).value h₀.ordinary,mul_smul_comm,map_smul,smul_eq_mul,mul_left_comm]
  refine ⟨?_,main,?_,?_⟩
  · intro h t hx
    simpa only [one_smul] using main (e := 1) (t := t) (by rw [one_smul]; exact hx) (s := h)
  · intro h t hx
    change Carries z w (-(p.combine p.dual p.moved h)) (a • -(r.combine r.dual r.moved t))
    rw [smul_neg]
    refine carry_neg (combine hv ?_)
    intro i j
    change Book.entry D i j * H (lift J u z (b.rear J q j) * h) =
      a * (Book.entry D i j * P (lift J u w (b.rear J q j) * t))
    rw [carry_density h₀.active ((hr j).mul hx),mul_left_comm]
  intro h t hx
  change Carries z w (p.combine p.correction p.rear h) (a • r.combine r.correction r.rear t)
  refine combine hv ?_
  intro i j
  change C i j * L (lift J u z (b.rear J q j) * h) =
    a * (C' i j * L (lift J u w (b.rear J q j) * t))
  rw [h₀.dual,((hr j).mul hx).value h₀.ordinary,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
