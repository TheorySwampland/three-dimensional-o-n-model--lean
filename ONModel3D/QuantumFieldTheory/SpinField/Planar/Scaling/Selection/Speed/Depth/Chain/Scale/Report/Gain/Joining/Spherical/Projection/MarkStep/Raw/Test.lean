module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Raw.Result

/-! Apply an arbitrary functional preserving equality against every
marked exterior. The rear row is still evaluated by the original kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Registration.Patch.Cut.Raw

open Network Network.Flow
open Network.Flow.Mark (Book)
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor grow)
open Mixed (Graph)
open Mixed.Terminal (Same)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F}
    {K : ℝ} {n : ℕ} {t ρ α : Spacing} {U w : Atlas.Space} {z : Anchor U}
    {g O : Graph} {b : Book κ} {o : F.Tables} {l : Grade.Gain F o}
    {η : Wide} {A C Δ : ℝ}
    (p : Grade.Raw l b η C A Δ)
    (Z : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (hZ : ∀ x y, Same p.L x y → Z x = Z y)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

include hZ in
theorem test_strip (he : F.ends = b.ends) (z : Anchor U)
    (ρ t : Spacing) (w : Atlas.Space) (X : Mark.Space ℝ) :
    Z X = Z (Mixed.project b p.L p.D w z.pole (z.center,ρ) X) +
      ∑ i : κ, (p.D (fun k : κ => ∑ j, (F.ends.left k j * correction F t p.δ j) *
        p.L (X * Mark.word ℝ ((image z ρ t (F.ends.outer j)).place w)))) i *
        ∑ j, (F.ends.right i j * factor F t p.δ j) *
          Z (Mark.word ℝ ((image z ρ t (F.ends.inner j)).place w)) := by
  let rear := p.D (fun k : κ => ∑ j, (F.ends.left k j * correction F t p.δ j) *
    p.L (X * Mark.word ℝ ((image z ρ t (F.ends.outer j)).place w)))
  let front := fun i : κ => ∑ j, (F.ends.right i j * factor F t p.δ j) •
    Mark.word ℝ ((image z ρ t (F.ends.inner j)).place w)
  let T := Mixed.project b p.L p.D w z.pole (z.center,ρ) X
  have hs : Same p.L X (T + ∑ i, rear i • front i) := by
    intro Y
    rw [mul_comm Y X,mul_add,mul_comm Y T]
    simp only [front,mul_sum,mul_smul_comm,map_add,map_sum,map_smul,smul_eq_mul]
    simpa only [Finset.mul_sum] using strip p he z ρ t w X Y
  refine (hZ _ _ hs).trans ?_
  simp only [front,map_add,map_sum,map_smul,smul_eq_mul]
  rfl

variable (h : Setup M K t α ρ n U g O)
    (a : Available M U w z α ρ n g O)

include h a in
theorem seed_state (j : Fin F.ends.count) :
    let f := image z ρ t (F.ends.inner j)
    f.state w b p.L p.D F = Mark.word ℝ (f.place w) := by
  have hd (i) : QFTInfra.Foundation.radius ((F.ends.inner j).point i) ≤ 4 :=
    (h.ready.fit.low j i).le.trans (by norm_num)
  have hf := h.pattern z hd (h.ready.fit.inner j)
  have hc := (h.range z hd).openAt a.room
  exact ordinary b p.L p.D h.ready.fit (legal h.ready.fit hf a.unit hc) (fun _ => rfl)

include hZ h a in
theorem test_step (he : F.ends = b.ends) :
    let V := fun y : Graph => Z (y.state w b p.L p.D F)
    let Y := fun y : Graph => y.value z.pole b p.L p.D F
    let G := fun m => grow U z α m g
    V (G n) = V (G (n+1)) +
      ∑ i : κ, (p.D (fun k : κ => ∑ j, (F.ends.left k j * correction F t p.δ j) *
        Y (union (G n) (image z ρ t (F.ends.outer j))))) i *
        ∑ j, (F.ends.right i j * factor F t p.δ j) *
          V (image z ρ t (F.ends.inner j)) := by
  simp only [Setup.project b p.L p.D h a,send p h a,seed_state p h a]
  exact test_strip p Z hZ he z ρ t w _

end Registration.Patch.Cut.Raw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
