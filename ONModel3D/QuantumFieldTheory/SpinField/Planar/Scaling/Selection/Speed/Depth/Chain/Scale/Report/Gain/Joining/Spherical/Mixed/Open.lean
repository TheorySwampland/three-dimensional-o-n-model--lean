module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Resolution

/-! Substitute the returned interior in both summands of the true
projector difference. This identity holds in every outer linear context. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    {w z : Atlas.Space} (q r : Sphere)

theorem difference (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : Clear b w z r) (y : Space J) :
    lift J z w (b.erase (induced L z w) D q y) - b.erase L D r (lift J z w y) =
      strips (induced L z w) D (b.front J r) (lift J w z ∘ b.rear J r) y -
      strips (induced L z w) D (lift J z w ∘ b.front J q) (b.rear J q) y := by
  rw [erase_eq,erase_eq,map_sub,sub_sub_sub_cancel_left]
  congr 1
  · unfold strips
    refine sum_congr rfl fun k _ => congrArg (· • b.front J r k) ?_
    refine sum_congr rfl fun j _ => congrArg (Book.entry D k j * ·) ?_
    change L (b.rear J r j * lift J z w y) =
      L (lift J z w (lift J w z (b.rear J r j) * y))
    rw [map_mul (lift J z w)]
    exact congrArg (fun p => L (p * lift J z w y)) (inverse_rear b _ hz hw h j).symm
  simp only [strips,map_sum,map_smul,Function.comp_apply]

namespace Graph

variable {g : Graph} {F : Frame κ} {d : ℝ}
    (hc : g.Clearance (d/2) F.ratio.val w) (hg : g.Internal d F.ratio.val)
    (hd : 16*F.protect ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (hp : g.Protected d F.ratio.val)
local notation "σ" => form (kinds (g.place w))
variable (t : Diagram.Chain (form (kinds (g.place w))) → Sphere)

include hc hg hd h hw hp

set_option maxHeartbeats 900000 in
theorem open_eq (j : Diagram.Chain (σ)) (ha : g.Aligned w F j)
    (ht : ∀ i < (σ).2.2 j+1, Clear b w (g.patch w j) (Book.sphere F.ratio (t j) i))
    (O : Space J →ₗ[J] J) :
    O (g.branch w b L D F (.inr j)) =
      O (b.packet L D F.ratio (t j) (g.input w b L D F j) ((σ).2.2 j+1)) +
        ∑ i ∈ range ((σ).2.2 j+1), (O (g.openAt w b L D F t j i true) -
          O (g.openAt w b L D F t j i false)) := by
  let z := g.patch w j
  let x := g.sourceAt w b L D F j
  let q := (g.initial w).2 j
  let n := (σ).2.2 j+1
  let Y := source b D F.ratio q z w (induced L z w) x
  have h₀ : Y 0 = g.input w b L D F j := reverse_input b L D hc hg hd h hw j
  have h₁ : g.branch w b L D F (.inr j) = Y n := by
    rw [branch_chain _ _ _ _ _ _ h,← h₀]
    exact chain_apply b L D F.ratio w z q x n
  rw [h₁,telescope b L D F.ratio (t j) Y n,h₀,packet_apply,map_add,map_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have he : x = b.state (induced L z w) D F ((g.subgraph w F j).place z) :=
    standard b L D hc hg hd h hw hp j ha
  have hdif := difference b L D (Book.sphere F.ratio q i)
    (Book.sphere F.ratio (t j) i) (show ‖z‖ = 1 from g.unit _) hw (ht i (mem_range.mp hi))
    (b.packet (induced L z w) D F.ratio q x i)
  have hs : Y (i+1) - erase b L D (Book.sphere F.ratio (t j) i) (Y i) = _ := hdif
  rw [hs,map_sub,map_sub,he]
  simp only [openAt,ite_true,Bool.false_eq_true,ite_false]
  rfl

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
