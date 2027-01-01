module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Open
import Mathlib.Tactic.Abel

/-! Transport a split to an arbitrary enclosing chart. Both
endpoints still use the original common functional. No iterated
change of magnetic kernel is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (B : Spacing) (q : Sphere)
    {w z t : Atlas.Space} {n i : ℕ}


omit [Fintype κ] in
theorem transfer_rear (ht : ‖t‖ = 1) (hz : ‖z‖ = 1)
    (h : Clear b t z q) (k : κ) :
    lift J z w (lift J t z (b.rear J q k)) = lift J t w (b.rear J q k) := by
  rw [Book.rear,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,map_smul,map_smul]
  exact congrArg (_ • ·) (transfer_word ht hz (h _ a))

omit [Fintype κ] in
theorem contract (ht : ‖t‖ = 1) (hz : ‖z‖ = 1) (h : Clear b t z q)
    (y : Space J) (hy : returns w t (lift J z w y)) (k : κ) :
    induced L t w (b.rear J q k * lift J w t (lift J z w y)) =
    induced L z w (lift J t z (b.rear J q k) * y) := by
  change L (lift J t w (_ * _)) = L (lift J z w (_ * _))
  unfold returns at hy
  rw [map_mul (lift J t w),map_mul (lift J z w),hy,transfer_rear b q ht hz h]

theorem difference (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hb : 1 ≤ B.val) (hu : usable z w q B n) (hi : i ≤ n)
    (r : Sphere) (h : Clear b t z r)
    (y : Space J) (hy : returns w t (lift J z w y)) :
    lift J w t (lift J z w (b.erase (induced L z w) D (Book.sphere B q i) y)) -
      b.erase (induced L t w) D r (lift J w t (lift J z w y)) =
      strips (induced L z w) D (b.front J r) (lift J t z ∘ b.rear J r) y -
        strips (induced L z w) D (lift J z t ∘ b.front J (Book.sphere B q i))
          (b.rear J (Book.sphere B q i)) y := by
  rw [erase_eq,erase_eq,map_sub,map_sub,sub_sub_sub_cancel_left]
  congr 1
  · simp only [strips,Function.comp_apply,contract b L r ht hz h y hy]
  simp only [strips,map_sum,map_smul,Function.comp_apply,
    transfer_front b B q hz hw hb hu i hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Read each split as a linear endomorphism of the product of
incoming native words. Both choices of rear position are retained. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (B : Spacing) (q : Sphere)
    {w z t : Atlas.Space} {n i : ℕ}


def slices (f g : κ → Space J) : Module.End J (Space J) where
  toFun := strips L D f g
  map_add' x y := by
    simp only [strips,mul_add,map_add,sum_add_distrib,add_smul]
  map_smul' c x := by
    simp only [strips,mul_smul_comm,map_smul,← smul_sum,smul_assoc,RingHom.id_apply]

def portal (w z t : Atlas.Space) (p : Sphere) (n i : ℕ) (a : Bool) :=
  let u := Book.sphere B p i
  let r := Book.sphere B q i
  let f := if a then b.front J u else lift J z t ∘ b.front J r
  let e := if a then lift J t z ∘ b.rear J u else b.rear J r
  (tail b (induced L t w) D B p n i).comp
    ((slices (induced L z w) D f e).comp (packet b (induced L z w) D B q i))

theorem portal_apply (w z t : Atlas.Space) (p : Sphere) (n i : ℕ) (a : Bool) (x : Space J) :
    portal b L D B q w z t p n i a x =
      let u := Book.sphere B p i
      let r := Book.sphere B q i
      let f := if a then b.front J u else lift J z t ∘ b.front J r
      let e := if a then lift J t z ∘ b.rear J u else b.rear J r
      tail b (induced L t w) D B p n i
        (strips (induced L z w) D f e (b.packet (induced L z w) D B q x i)) := by
  rw [portal]
  dsimp only [LinearMap.comp_apply]
  rw [packet_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Telescope a native chain in the chart of any enclosing branch,
including the root. Children may come from arbitrary charts. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (B : Spacing) (q : Sphere)
    {w z t : Atlas.Space} {n i : ℕ}


set_option maxHeartbeats 950000 in
theorem translate (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hb : 1 ≤ B.val) (hu : usable z w q B n) (hu' : usable z t q B n)
    (p : Sphere) (hp : ∀ i < n+1, Clear b t z (Book.sphere B p i))
    (x : Space J) (hx : returns w z x) (ht' : returns w t x)
    (O : Space J →ₗ[J] J) :
    O (lift J w t (chain b L D B w z q x (n+1))) =
      O (packet b (induced L t w) D B p (n+1) (lift J w t x)) +
      ∑ i ∈ range (n+1),
        (O (portal b L D B q w z t p (n+1) i true (lift J w z x)) -
         O (portal b L D B q w z t p (n+1) i false (lift J w z x))) := by
  let y := fun i => b.packet (induced L z w) D B q (lift J w z x) i
  let Y := fun i => lift J w t (lift J z w (y i))
  have he (i) : chain b L D B w z q x i = lift J z w (y i) := by
    exact ((congrArg (fun v => chain b L D B w z q v i) hx).symm).trans
      (chain_apply b L D B w z q (lift J w z x) i)
  have h₀ : Y 0 = lift J w t x := congrArg (lift J w t) hx
  rw [he (n+1)]
  change O (Y (n+1)) = _
  rw [telescope b (induced L t w) D B p Y,h₀,map_add,map_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have hr : returns w t (lift J z w (y i)) := by
    rw [← he]
    exact return_chain b L D B q hz hw ht hb hu hu' ht' i (mem_range.mp hi).le
  have hd := difference b L D B q hz hw ht hb hu (Nat.le_of_lt_succ (mem_range.mp hi))
    _ (hp i (mem_range.mp hi)) (y i) hr
  change Y (i+1) - erase b (induced L t w) D (Book.sphere B p i) (Y i) = _ at hd
  rw [hd,map_sub,map_sub,portal_apply,portal_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
