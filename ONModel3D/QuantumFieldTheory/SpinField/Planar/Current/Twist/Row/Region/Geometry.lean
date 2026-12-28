module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Sieve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Periodic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.At

/-! The ordinary graph of a periodic cube is uniformly controlled
on every fixed translated box. A positive field gives the upper
comparison, and it can be chosen separately for each displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Temperature (two)
open Susceptibility.Average (Rotor)
open Current.Field (rotor magnet magnet_zero state field_bounds two_limit)
open Bridge (response response_mono)
open scoped Topology

def graph (P : Side) := (rotor P (h := 0) le_rfl).base

def place {P : Side} (z : Cube P) (x : Site) := project P x + z

theorem pair_cap {P : Side} {q : Cube P → ℝ} (hq : q ≤ 1) (x y : Cube P)
    {h : ℝ} (hh : 0 ≤ h) :
    response (graph P) q x y ≤ two (N := 2) betaChi (project P) 0 h (y-x) := by
  rw [← Current.Field.Split.periodic_pair hh x y]
  refine (response_mono (graph P) hq x y).trans ?_
  have he := ordinary_le (rotor P hh) 1 x y
  rw [Rotor.extend_one,Current.Field.Ghost.ordinary] at he
  exact he

theorem eventual_pair (x y : Site) : ∀ᶠ P : Side in atTop, ∀ z : Cube P, ∀ q : Cube P → ℝ,
    q ≤ 1 → response (graph P) q (place z x) (place z y) ≤
      2 * spinTwoPoint (XY.freeState betaChi) (y-x) := by
  have hp := Bridge.Arm.spinTwoPoint_pos betaChi_pos (y-x)
  have h₀ : ∀ᶠ h : ℝ in 𝓝[>] 0, magnet h ^ 2 < spinTwoPoint (XY.freeState betaChi) (y-x) :=
    (magnet_zero.pow 2).eventually_lt_const (by simpa using hp)
  obtain ⟨h,hh,h₁⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and h₀).exists
  have h₂ : twoPoint (state h) (y-x) < 2 * spinTwoPoint (XY.freeState betaChi) (y-x) := by
    refine (field_bounds free_at_chi hh (y-x)).2.1.trans_lt ?_
    rw [twoPoint_eq]
    linarith only [h₁]
  filter_upwards [(two_limit hh (y-x)).eventually_lt_const h₂] with P he z q hq
  refine (pair_cap hq _ _ hh.le).trans ?_
  rw [place,place,add_sub_add_right_eq_sub,← map_sub]
  exact he.le

theorem eventual_full (s : ℕ) : ∀ᶠ P : Side in atTop, ∀ z : Cube P, ∀ q : Cube P → ℝ,
    q ≤ 1 → Jump.full (graph P) q (place z) betaChi s := by
  have he : ∀ᶠ P : Side in atTop, ∀ x ∈ box (3*s), ∀ y ∈ box (3*s),
      ∀ z : Cube P, ∀ q : Cube P → ℝ,
        q ≤ 1 → response (graph P) q (place z x) (place z y) ≤
          2 * spinTwoPoint (XY.freeState betaChi) (y-x) :=
    (eventually_all_finset _).mpr fun x _ =>
      (eventually_all_finset _).mpr fun y _ => eventual_pair x y
  exact he.mono fun _ h z q hq x hx y hy => h x hx y hy z q hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
end

/-! Embed a free box in the intact part of the periodic graph.
The ordinary short-leg comparison is therefore insensitive to
arbitrary residual radii beyond the intact box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open NonGaussian Threshold StatisticalMechanics PhaseDiagram Decay.Radial
open PhaseDiagram.Threshold (Side Cube project)
open Susceptibility.Kernel (lift lift_project project_lift)
open Scaling.Thermal Scaling.Thermal.Length
open Bridge (response freeGraph)
open Bridge.Chain.Signed (environment)
open Critical (mem_box_norm)

variable {P : Side} {m s B : ℕ} {z : Cube P} {q : Cube P → ℝ} {x : Site}

def position (z y : Cube P) := lift (y-z)

theorem place_position (z y : Cube P) : place z (position z y) = y := by
  rw [place,position,project_lift,sub_add_cancel]

theorem position_place (hm : 2*m < P.val) (z : Cube P) (hx : x ∈ box m) :
    position z (place z x) = x := by
  rw [position,place,add_sub_cancel_right]
  exact lift_project ((Nat.mul_le_mul_left _ (mem_box_iff.mp hx)).trans_lt hm)

theorem mem_iff {y : Cube P} : y ∈ ball m z ↔ position z y ∈ box m :=
  mem_ball.trans mem_box_iff.symm

theorem place_mem (hm : 2*m < P.val) (z : Cube P) (hx : x ∈ box m) :
    place z x ∈ ball m z := by
  rwa [mem_iff,position_place hm z hx]

def vertex (hm : 2*m < P.val) (z : Cube P) : ↥(box m) ↪ Cube P where
  toFun x := place z x.val
  inj' x y h := Subtype.ext ((position_place hm z x.property).symm.trans
    ((congrArg (position z) h).trans (position_place hm z y.property)))

def bond (hm : 2*m < P.val) (z : Cube P) :
    ↥(XY.Current.internalBonds (box m)) ↪ Susceptibility.Torus.Edge P where
  toFun e := (place z e.val.1,e.val.2)
  inj' e f h := by
    have he : (place z e.val.1,e.val.2) = (place z f.val.1,f.val.2) := h
    refine Subtype.ext (Prod.ext ?_ (Prod.mk.inj he).2)
    exact (position_place hm z (XY.Current.mem_internal.mp e.property).1).symm.trans
      ((congrArg (position z) (congrArg Prod.fst he)).trans
        (position_place hm z (XY.Current.mem_internal.mp f.property).1))

theorem embed (hm : 2*m < P.val) (hq : Fresh (ball m z) q) (i j : ↥(box m)) :
    response (freeGraph betaChi_pos.le (box m)) 1 i j ≤
      response (graph P) q (place z i.val) (place z j.val) := by
  let g := freeGraph betaChi_pos.le (box m)
  let ι := vertex hm z
  let κ := bond hm z
  have hl (e) : (graph P).left (κ e) = ι (g.left e) := rfl
  have hr (e) : (graph P).right (κ e) = ι (g.right e) := by
    change place z e.val.1 + project P (Pi.single e.val.2 1) =
      place z (e.val.1 + Pi.single e.val.2 1)
    rw [place,place,map_add,add_right_comm]
  have hu (x : ↥(box m)) : q (ι x) = 1 := hq.2.2 _ (place_mem hm z x.property)
  have hw (e) : g.coupling e ≤ (environment (graph P) q).coupling (κ e) := by
    change g.coupling e ≤ (graph P).weaken q (κ e)
    rw [Bridge.Graph.weaken,hl,hr,hu,hu,Real.sqrt_one,mul_one,mul_one]
    exact le_rfl
  have h := Ring.Patch.dipole_mono g (environment (graph P) q) ι κ hl hr hw i j
  change response g 1 i j ≤ response (graph P) q (ι i) (ι j)
  rw [Bridge.response_one,response,hu,hu,Real.sqrt_one,one_mul,one_mul]
  exact h

theorem interior (hB : 6 ≤ B) (hs : 2*(4*s) < P.val) (hq : Fresh (ball (4*s) z) q) :
    Jump.interior (graph P) (place z) q betaChi B s := by
  have hclear : Linear.Clear (N := 4*s) 1 0 (4*s) :=
    ⟨zero_le_one,le_rfl,fun x hx => by simpa using hx,fun _ _ => rfl⟩
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  intro i hi v hv
  let T := Arrival.place (4*s) 0
  have he (x : Site) (hx : x ∈ box (4*s)) : (T x).val = x := by
    change (Arrival.place (4*s) 0 x).val = x
    rw [Arrival.place_eq hclear.room _ hx,zero_add]
  have h₀ := Remote.short (q := 1) hβ hB id hclear i hi v hv
  have h₁ := embed hs hq (T i) (T (i+v))
  have h₂ : i+v ∈ box (4*s) := by
    rw [mem_box_norm]
    refine (norm_add_le _ _).trans ?_
    have hvis := (mem_box_norm.mp hv).trans (Nat.cast_le.mpr (Nat.div_le_self s B))
    exact (add_le_add (mem_box_norm.mp hi) hvis).trans
      (by exact_mod_cast (show 3*s+s ≤ 4*s by omega))
  rw [he i (Critical.Cut.box_subset (by omega) hi),he _ h₂] at h₁
  exact h₀.trans (add_le_add h₁ le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
end

/-! Centered coordinates on an intact neighborhood of a periodic
test. The lift need only preserve jumps with one endpoint there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open NonGaussian Threshold StatisticalMechanics PhaseDiagram Decay.Radial
open PhaseDiagram.Threshold (Side Cube project)
open Scaling.Thermal.Length
open Critical (mem_box_norm)
open Bridge (response)
open Weak (ghost target erase)
open Weak.Choose (At)

variable {P : Side} {m n s t L l : ℕ} {o i j : Cube P} {z : Site}

theorem place_add (o : Cube P) (z x : Site) : place o (x+z) = place (place o z) x := by
  rw [place,map_add,add_assoc]
  rfl

theorem position_shift (hm : 2*(m+n) < P.val) (hz : z ∈ box m)
    (hi : i ∈ ball n (place o z)) :
    position o i-z = position (place o z) i := by
  have hv := mem_iff.mp hi
  have hw : position (place o z) i + z ∈ box (m+n) := by
    rw [mem_box_norm,Nat.cast_add,add_comm (m:ℝ)]
    exact (norm_add_le _ _).trans (add_le_add (mem_box_norm.mp hv) (mem_box_norm.mp hz))
  have he := position_place hm o hw
  rw [place_add,place_position] at he
  rw [he,add_sub_cancel_right]

theorem shifted_ball (hm : 2*(m+n) < P.val) (hz : z ∈ box m) :
    i ∈ ball n (place o z) ↔ position o i-z ∈ box n := by
  constructor
  · intro h
    rw [position_shift hm hz h]
    exact mem_iff.mp h
  intro h
  have he := place_mem (by omega : 2*n < P.val) (place o z) h
  rwa [← place_add,sub_add_cancel,place_position] at he

theorem position_step (ho : 2*(m+1) < P.val) (o : Cube P) (i j : Cube P)
    (he : (graph P).jump i j ≠ 0) (hj : position o j ∈ box m) :
    ‖position o i - position o j‖ = 1 := by
  have h : ∀ x : Site, ‖x‖ = 1 → i = place j x → ‖position o i - position o j‖ = 1 := by
    intro x h₀ h₁
    have hx : x ∈ box 1 := mem_box_norm.mpr (by simp [h₀])
    have hx' : i ∈ ball 1 (place o (position o j)) := by
      rw [place_position,h₁]
      exact place_mem (by omega : 2*1 < P.val) j hx
    rw [position_shift ho hj hx',place_position,h₁,position_place (by omega : 2*1 < P.val) j hx]
    exact h₀
  obtain ⟨⟨⟨u,k⟩,d⟩,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  split at hw
  · rename_i hu
    cases d
    · change u = i ∧ u + project P (Pi.single k 1) = j at hu
      refine h (-(Pi.single k 1)) (by simp [Pi.norm_single]) ?_
      rw [place,map_neg,← hu.2,← hu.1]
      abel
    · change u + project P (Pi.single k 1) = i ∧ u = j at hu
      refine h (Pi.single k 1) (by simp [Pi.norm_single]) ?_
      rw [place,← hu.1,← hu.2,add_comm]
  exact (hw rfl).elim

theorem mean_ball (hm : 2*m < P.val) (o a : Cube P) (q : Cube P → ℝ) :
    Jump.mean (graph P) q (place o) (box m) a =
      (∑ i ∈ ball m o, response (graph P) q a i) / (ball m o).card := by
  have he : (box m).card = (ball m o).card :=
    le_antisymm (Finset.card_le_card_of_injOn (place o) (fun _ h => place_mem hm o h)
      (fun _ hx _ hy h => (position_place hm o hx).symm.trans
        ((congrArg (position o) h).trans (position_place hm o hy))))
      (ball_upper _ _)
  rw [Jump.mean,he]
  refine congrArg (· / ((ball m o).card:ℝ)) (Finset.sum_bij (fun x _ => place o x) ?_ ?_ ?_ ?_)
  · exact fun _ h => place_mem hm o h
  · exact fun _ hx _ hy h => (position_place hm o hx).symm.trans
      ((congrArg (position o) h).trans (position_place hm o hy))
  · exact fun y hy => ⟨position o y,mem_iff.mp hy,place_position ..⟩
  · exact fun _ _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
