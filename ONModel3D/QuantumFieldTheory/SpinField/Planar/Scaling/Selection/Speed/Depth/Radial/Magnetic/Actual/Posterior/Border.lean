module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Input

/-! Replace the standard perturbation by one with an outer shell
removed. Every removed summand is outside half the fine radius,
and the total shell has moderate moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Insertion
open Meet.Restart.Layer (potential)

def radius (m n : ℕ) := combine n m / 16 + 1

def innerBox (m n : ℕ) := box (3 * combine n m / 4)

def wholeBox (m n : ℕ) := box (combine (n+1) m)

def border (m n : ℕ) := wholeBox m n \ innerBox m n

theorem inner_subset (m n : ℕ) : innerBox m n ⊆ wholeBox m n := by
  refine Critical.Cut.box_subset ?_
  have ht : combine n m ≤ combine (n+1) m :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ n)) _
  omega

theorem border_supported (hk : K.push q = q) (n : ℕ) (hn : 16 ≤ n) (x : regular hk) :
    Supported (box (combine (n+1) m + radius m n) \ box (combine n m / 2))
      (sumAt hk (border m n) (radius m n) x) := by
  refine sumAt_supported hk x fun u hu r hr i hi => ?_
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨Critical.Cut.box_subset (Nat.add_le_add_left hr _)
    (translated_box_mem h₁ hi),?_⟩
  intro he
  apply h₂
  have hi' : u ∈ StatisticalMechanics.move i (box r) := by
    rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,norm_sub_rev,
      ← Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box]
    exact hi
  refine Critical.Cut.box_subset ?_ (translated_box_mem he hi')
  have hx := le_combine n m
  unfold radius at hr
  omega

def shell (hk : K.push q = q) (hh : Homogeneous q)
    (h : Insertion.Row Unit hk) (h₀ : h 0 = 0) : Stage Unit hk where
  level n := n+1
  range _ := ⟨Nat.le_succ _,le_rfl⟩
  extra n d := -sumAt hk (border m n) (radius m n) (h d)
  zero n := by rw [h₀,sumAt_zero,neg_zero]
  bound d := (sumAt_moderate hk hh (h d) (V := border m) (r := radius m)
    (.of_forall fun _ => sdiff_subset)).neg
  outside d := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have ht := (Supported.zero hk _).sub (border_supported hk n hn (h d))
    rw [zero_sub] at ht
    exact ⟨_,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
