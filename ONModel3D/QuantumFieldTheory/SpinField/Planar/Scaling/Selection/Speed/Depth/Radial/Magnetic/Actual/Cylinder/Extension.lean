module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Panel

/-! Projective rows with a polynomial moment bound extend to all
regular tests with the same constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

abbrev Family (A : Type) := ∀ n : ℕ, Row A n

def Linked (F : Family A) : Prop :=
  ∀ {r n} (hn : r ≤ n) (f : Test A r), F n (lift hn f) = F r f

def Rate (q : Letters A) (k a : ℕ) (C : ℝ) (F : Family A) : Prop :=
  ∀ n (f : Test A n), |F n f| ≤ C * (1+(n:ℝ))^a * normAt q k f

variable {F : Family A} {C : ℝ}

def entry (F : Family A) (n : ℕ) : regular hk →ₗ[ℝ] ℝ :=
  (F n).comp ((slice hk n).comp (regular hk).subtype)

theorem entry_le (h : Rate q k a C F) (x : regular hk) (n : ℕ) :
    ‖entry hk F n x‖ ≤ C * Moment.price hk a k x.val n := by
  rw [Real.norm_eq_abs]
  refine (h n (slice hk n x.val)).trans_eq ?_
  rw [slice_norm,Moment.price,Meet.Reading.Orbit.weight,add_comm 1,mul_assoc]

def Sums (F : Family A) := ∀ x : regular hk, Summable (fun n => entry hk F n x)

theorem sums (hk' : 2 ≤ k) (h : Rate q k a C F) : Sums hk F := fun x =>
  Summable.of_norm_bounded ((Moment.total hk a k hk' x).summable.mul_left C) (entry_le hk h x)

def extend (h : Sums hk F) : Module.Dual ℝ (regular hk) where
  toFun x := ∑' n, entry hk F n x
  map_add' x y := by
    simp only [map_add]
    exact (h x).tsum_add (h y)
  map_smul' b x := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul]
    exact tsum_mul_left

theorem extend_le (h : Sums hk F) (hk' : 2 ≤ k) (hb : Rate q k a C F) (x : regular hk) :
    |extend hk h x| ≤ C * Moment.size hk a k x.val := by
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (h x).norm).trans ?_
  exact ((h x).norm.tsum_le_tsum (entry_le hk hb x)
    ((Moment.total hk a k hk' x).summable.mul_left C)).trans_eq
    ((Moment.total hk a k hk' x).mul_left C).tsum_eq

theorem extend_inject (h : Sums hk F) (hl : Linked F) (n : ℕ) (f : Test A n) :
    extend hk h (inject hk n f) = F n f := by
  let x := (Hilbert.tests q).expand (box n) f
  have hx : (source hk).localize (cubes.box (n+1)) x = x :=
    (source hk).localize_expand (Subset.refl _) f
  change ∑' i, F i (slice hk i x) = F n f
  rw [tsum_eq_sum (s := range (n+1+1)) (fun i hi => ?_)]
  · have hc := congrArg ((F (n+1)).comp (tab hk (n+1))) ((source hk).sum_slice cubes (n+1) x)
    rw [map_sum,hx,LinearMap.comp_apply,show tab hk (n+1) x = _ from tab_expand hk (Nat.le_succ n) f,
      hl (Nat.le_succ n)] at hc
    refine Eq.trans ?_ hc
    exact sum_congr rfl fun i hi => by
      rw [LinearMap.comp_apply,slice_lift hk (mem_range_succ_iff.mp hi),hl _]
  · have hi' : n+1 < i := by simpa only [mem_range_succ_iff,not_le] using hi
    change F i (tab hk i ((source hk).slice cubes i x)) = 0
    rw [Meet.Restart.Layer.supported_layer hk hx hi',map_zero,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
