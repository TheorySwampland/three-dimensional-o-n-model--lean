module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Universal
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Positivity

/-! A common normed space of cylinder tests for all moving laws.
The norm records the uniform error after restriction to each cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open BoundedContinuousFunction Filter Reference Meet Meet.Reading Meet.Correction Finset
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]

def weight (n : ℕ) : ℝ := (1 + (n : ℝ)) ^ n * 2 ^ n

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

def fill (S : Finset Site) (x : ↥S → A) (i : Site) : A :=
  if hi : i ∈ S then x ⟨i,hi⟩ else Classical.arbitrary A

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] in
theorem fill_restrict {S T : Finset Site} (h : S ⊆ T) (z : Site → A) :
    S.restrict (fill T (T.restrict z)) = S.restrict z := by
  ext i
  exact dite_eq_left (h i.property)

def crop (n : ℕ) (f : C(Site → A,ℝ)) :=
  (Universal.tests A).expand (cubes.box n) (f ∘ fill (cubes.box n))

theorem crop_apply (n : ℕ) (f : C(Site → A,ℝ)) (z : Site → A) :
    crop n f z = f (fill (cubes.box n) ((cubes.box n).restrict z)) := by
  rw [crop,Tests.expand,ContinuousMap.sum_apply]
  simp only [Universal.tests,ContinuousMap.smul_apply,smul_eq_mul,Universal.value,
    Function.comp_apply,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]

theorem crop_word (S : Finset Site) (x : ↥S → A) :
    ∀ᶠ n in atTop, crop n (Universal.word S x) = Universal.word S x := by
  obtain ⟨j,hj⟩ := cubes.cover S
  filter_upwards [eventually_ge_atTop j] with n hn
  ext z
  rw [crop_apply,Universal.value,Universal.value,fill_restrict (hj.trans (cubes.increase hn))]

def row (f : C(Site → A,ℝ)) : ℕ → C(Site → A,ℝ)
  | 0 => f
  | n+1 => weight n • (f - crop n f)

def core (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] :
    Submodule ℝ (ℕ →ᵇ C(Site → A,ℝ)) where
  carrier := {v | (∀ n, v (n+1) = row (v 0) (n+1)) ∧ ∀ᶠ n in atTop, v (n+1) = 0}
  zero_mem' := by
    refine ⟨fun n => ?_,.of_forall fun _ => rfl⟩
    ext z
    simp [row,crop_apply]
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    constructor
    · intro n
      ext z
      simp only [_root_.add_apply,hu,hv,row,ContinuousMap.smul_apply,
        ContinuousMap.sub_apply,ContinuousMap.add_apply,crop_apply,smul_eq_mul,
        add_sub_add_comm,mul_add]
    filter_upwards [hu',hv'] with n h k
    rw [_root_.add_apply,h,k,add_zero]
  smul_mem' := by
    rintro a u ⟨hu,hu'⟩
    constructor
    · intro n
      ext z
      simp only [_root_.smul_apply,hu,row,ContinuousMap.smul_apply,
        ContinuousMap.sub_apply,crop_apply,smul_eq_mul,← mul_sub,mul_left_comm]
    filter_upwards [hu'] with n h
    rw [_root_.smul_apply,h,smul_zero]

abbrev Space (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] :=
  ↥(core A)

instance : NormedAddCommGroup (Space A) :=
  Submodule.normedAddCommGroup (E := BoundedContinuousFunction ℕ C(Site → A,ℝ)) (core A)

instance : NormedSpace ℝ (Space A) :=
  Submodule.normedSpace (E := BoundedContinuousFunction ℕ C(Site → A,ℝ)) (core A)

def read : Space A →L[ℝ] C(Site → A,ℝ) :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : ℕ)).comp (core A).subtypeL

theorem injective : Function.Injective (read (A := A)) := by
  intro f g h
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro n
  cases n with
  | zero => exact h
  | succ n =>
    exact (f.property.1 n).trans
      ((congrArg (fun u => row u (n+1)) h).trans (g.property.1 n).symm)

theorem bounded (f : C(Site → A,ℝ)) (h : ∀ᶠ n in atTop, crop n f = f) :
    ∃ C : ℝ, ∀ n, ‖row f n‖ ≤ C := by
  have ht : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖row f n‖) := by
    refine ⟨0,eventually_map.mpr ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    cases n with
    | zero => omega
    | succ n => simp [row,hN n (by omega)]
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  exact ⟨C,fun n => hC ⟨n,rfl⟩⟩

def lift (f : C(Site → A,ℝ)) (h : ∀ᶠ n in atTop, crop n f = f) : Space A :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (row f) (bounded f h).choose
    (bounded f h).choose_spec,fun _ => rfl,h.mono fun n hn => by
      change weight n • (f - crop n f) = 0
      rw [hn,sub_self,smul_zero]⟩

theorem read_lift (f : C(Site → A,ℝ)) (h : ∀ᶠ n in atTop, crop n f = f) :
    read (lift f h) = f := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
