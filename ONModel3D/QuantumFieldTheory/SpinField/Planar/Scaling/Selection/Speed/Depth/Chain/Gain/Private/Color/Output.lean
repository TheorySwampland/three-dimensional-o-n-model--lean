module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask

/-! The signed derivative of the masked rule respects color
covariance because the transmitted bits only see the signed bit
marginal of the replaced row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Layer.Band.Tree (child)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

private theorem differential_bits {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    (p : I → Law (A × Tag.Bits)) (v : I → A × Tag.Bits → ℝ)
    (K : (I → A × Tag.Bits) → Law (A × Tag.Bits)) (T : (I → Tag.Bits) → Law Tag.Bits)
    (hK : ∀ y, Tag.marginal (K y) = T (fun i => (y i).2)) (b : Tag.Bits) :
    (∑ a, differential p v (fun y => (K y).mass (a,b))) =
      differential (fun i => Tag.marginal (p i)) (fun i c => ∑ a, v i (a,c))
        (fun y => (T y).mass b) := by
  have hs (i : I) (c : A × Tag.Bits) :
      (∑ a, v i c * (Law.array p).mean (fun y => (K (Function.update y i c)).mass (a,b))) =
        v i c * (Law.array fun j => Tag.marginal (p j)).mean
          (fun y => (T (Function.update y i c.2)).mass b) := by
    rw [← Finset.mul_sum,← Law.mean_sum]
    refine congrArg (v i c * ·) ?_
    calc
      _ = (Law.array p).mean
          (fun y => (T (Function.update (fun j => (y j).2) i c.2)).mass b) := by
        refine congrArg (Law.array p).mean (funext fun y => ?_)
        change (Tag.marginal (K (Function.update y i c))).mass b = _
        rw [hK]
        exact congrArg (fun a => (T a).mass b) (Function.comp_update Prod.snd y i c)
      _ = _ := Tag.array_mean p (fun y => (T (Function.update y i c.2)).mass b)
  simp only [differential]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [hs,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem differential_carries {I : Type} [Fintype I] [DecidableEq I]
    (g : Tag.Color) {p q : I → Law Tag.Bits} {v u : I → Tag.Bits → ℝ}
    (hp : ∀ i, g.Carries (p i) (q i)) (hv : ∀ i b, u i (g.bits b) = v i b)
    (T : (I → Tag.Bits) → Law Tag.Bits)
    (hT : ∀ y, g.Carries (T y) (T (fun i => g.bits (y i)))) (b : Tag.Bits) :
    differential q u (fun y => (T y).mass (g.bits b)) =
      differential p v (fun y => (T y).mass b) := by
  unfold differential
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp g.bits]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hv]
  refine congrArg (v i c * ·) ?_
  let e := Equiv.arrowCongr (Equiv.refl I) g.bits
  rw [Law.mean,← e.sum_comp,Law.mean]
  refine Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) ?_ ?_
  · exact Finset.prod_congr rfl fun j _ => hp j (y j)
  · change (T (Function.update (g.bits ∘ y) i (g.bits c))).mass (g.bits b) =
      (T (Function.update y i c)).mass b
    rw [← Function.comp_update g.bits y i c]
    exact hT (Function.update y i c) b

theorem Colored.output {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {l : ℕ}
    {P : Sensor (A × Tag.Bits) 0 l} {V : Ω → A × Tag.Bits → ℝ}
    (h : Colored V) (hP : Tag.Aligned l P.read)
    (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A) (e : Tag.Gain)
    (freq : ℝ) (u : J → RealTest) (m : ℕ) (z t : ℝ) :
    Colored (Private.output m (Mask.update ψ f R e freq u m z t) P V) := by
  intro g U hU σ b
  let w (a : Option I) := Mask.weight (Stair.stencil m (Tag.tests ψ f a))
  let v (j : J) := Mask.weight (Stair.stencil m (u j))
  let K := Mask.update ψ f R e freq u m z t
  let T := Tag.transmit w v m z t e freq
  have hK (y : Word (A × Tag.Bits) m) : Tag.marginal (K 0 y) = T (fun i => (y i).2) := by
    dsimp only [K]
    rw [Mask.update_eq]
    exact Tag.kernel_marginal w v m z t e freq R 0 y
  change (∑ a, Private.output m K P V (rotateConfig U σ) (a,g.bits b)) =
    ∑ a, Private.output m K P V σ (a,b)
  simp only [Private.output]
  rw [differential_bits _ _ _ T hK,differential_bits _ _ _ T hK]
  refine differential_carries g (fun i => hP.rotated g U hU σ (child m 0 i)) ?_ T
    (Tag.transmit_move w v m z g t e freq) b
  intro i c
  exact h g U hU (StatisticalMechanics.shift (center 0 l i.val) σ) c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
