module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise

/-! Remove the central child from each input. The same mask is
used for both marker coordinates of every test, so the updated
two-bit marginal retains its exact signed permutation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask

open MeasureTheory StatisticalMechanics Critical Layer.Match
open Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

def weight (w : Site → ℝ) (i : Site) := if i = 0 then 0 else w i

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

def coefficient (m : ℕ) (f : I → RealTest) (g : J → RealTest) (d : Normalize.Slot I J) :=
  weight (Stair.coefficient m f g d)

def vector (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ)
    {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L) :=
  Noise.average 0 L m (Tag.average P) z (coefficient m (Tag.menu ψ f) g)
    (Stair.color J Prod.snd)

variable (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)

def update :=
  Draw.step m (Tag.mark (A := A)) z (coefficient m (Tag.menu ψ f) g)
    (Stair.color J Prod.snd) (Normalize.table J t (Tag.channel e R freq))

theorem update_eq : update ψ f R e freq g m z t =
    Tag.kernel (fun i => weight (Stair.stencil m (Tag.tests ψ f i)))
      (fun j => weight (Stair.stencil m (g j))) m z t e freq R := by
  have he : coefficient m (Tag.menu ψ f) g =
      Tag.weights (fun i => weight (Stair.stencil m (Tag.tests ψ f i)))
        (fun j => weight (Stair.stencil m (g j))) := by
    funext d
    cases d <;> rfl
  rw [update,he]
  rfl

theorem updated {L : ℕ} {P : Sensor (A × Tag.Bits) 0 L}
    (h : Tag.Aligned L P.read) (n : ℕ) :
    Tag.Aligned (combine (extent m n) L)
      (Layer.Band.Tree.iterate (update ψ f R e freq g m z t) P n).output.read := by
  rw [update_eq]
  exact h.iterate _ _ _ _ _ _ _ _ _

theorem independent (i : Site) (w v : Word (A × Tag.Bits) m)
    (h : ∀ x : ↥(box m), x.val ≠ 0 → w x = v x) :
    update ψ f R e freq g m z t i w = update ψ f R e freq g m z t i v := by
  unfold update Draw.step Draw.signals Draw.reading Draw.sample
  refine congrArg _ (funext fun d => Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x.val = 0
  · simp only [coefficient,weight,hx,ite_true,zero_mul]
  rw [h x hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask
end
