module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Screen

/-! A mark keeps its original chart and label. Only the finite endpoint words and the reading used for their contractions change charts. -/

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

variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    {C C' : Matrix κ κ J} {B : Spacing} {q : Sphere} {i n : ℕ}

def segment (C : Matrix κ κ J) (L H : Space J →ₗ[J] J)
    (z u : Atlas.Space) (q : Sphere) (B : Spacing) (k : ℕ → Bool) (e : ℕ → ι)
    (x : Branch (Space J) ι) : ℕ → Branch (Space J) ι
  | 0 => x
  | n+1 => (screen b D L H C u z (Book.sphere B q n)).wall.pass (k n) (e n)
      (segment C L H z u q B k e x n)

variable (k : ℕ → Bool) (e : ℕ → ι)

theorem segment_base (n : ℕ) :
    (segment b D C L H z u q B k e x n).base = chain b L D B z u q x.base n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [segment,Wall.pass,ih,chain]; rfl

theorem segment_complete {s : Finset ι} (he : ∀ j < n, e j ∈ s) (hx : x.Complete s) :
    (segment b D C L H z u q B k e x n).Complete s := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [segment]
    exact Wall.complete _ (he n (Nat.lt_succ_self n))
      (ih (fun j hj => he j (Nat.lt_succ_of_lt hj))) _

theorem segment_match (hr : Agreement z w a L H P C C') (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (hb : 1 ≤ B.val) (ht : usable u z q B n) (ht' : usable u w q B n)
    (hx : Matched z w a x y) (hi : i ≤ n+1) :
    Matched z w a (segment b D C L H z u q B k e x i)
      (segment b D C' L P w u q B k e y i) := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [segment,segment]
    have h₁ := Nat.le_of_succ_le_succ hi
    exact (screen_step b D hr (Carries.front b hu hz hb ht ht' h₁)
      (Carries.rear b hu hz hb ht ht' h₁)).pass _ _ (ih (Nat.le_of_succ_le hi))

open Letter.Period.Magnetic.Insertion.Tree.Route (hit)

omit [Fintype κ] in
theorem rear_fixed (z : Atlas.Space) (q : Sphere) (j : κ) :
    lift J z z (b.rear J q j) = b.rear J q j := by
  rw [Book.rear,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,lift_word]
  have he (O : Family) : place z z O = O := by
    cases O
    simp [place,Function.comp_def,item_self]
  rw [he]

omit [Fintype κ] in
theorem screen_same (z : Atlas.Space) (q : Sphere) :
    screen b D L H C z z q = Letter.Period.Magnetic.Insertion.Tree.Route.physical b L H D C q := by
  simp only [screen,Letter.Period.Magnetic.Insertion.Tree.Route.physical,front_fixed,rear_fixed]

theorem segment_same (z : Atlas.Space) (p : Point 2) (q : Sphere) (x : Branch (Space J) Sphere)
    (n : ℕ) :
    segment b D C L H z z q B (hit p ∘ Book.sphere B q) (Book.sphere B q) x n =
      Letter.Period.Magnetic.Insertion.Tree.Route.packet (Letter.Period.Magnetic.Insertion.Tree.Route.physical b L H D C) B p q x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [segment,screen_same,ih]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
