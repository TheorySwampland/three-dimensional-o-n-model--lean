module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Coefficient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Every internally invariant flux gives a single coefficient for
both spin components. Subtracting this coefficient gives a strict
power gain in the magnetic unit of the outer wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Stress.Fixed
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate.Single

def mark (X : Observable) (i : Fin 2) : Observable := X * spin i

def beta (ν : State) (X : Observable) := coefficient ν (mark X 0)

structure Axis (ν : State) (α C : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  gain : 0 < α
  small : α ≤ 1/8
  positive : 0 < C
  fit : Uniform ν α C

variable {ν : State} {α C L : ℝ} {l R : ℕ} {X Y : Observable}

theorem axis (hν : IsFreeBoundaryState betaChi ν) : ∃ α C : ℝ, Axis ν α C := by
  obtain ⟨α,D,a⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨C,hC,h⟩ := Selection.Observation.Estimate.Single.prediction_bound a
  exact ⟨α,C,hν,a.pos,a.small,hC,h⟩

theorem mark_bound (h : IsBoundedObservable X) (i : Fin 2) :
    IsBoundedObservable (mark X i) := h.mul (coordinate_bounded 0 i)

theorem mark_support (h : DependsOn X (box l : Set Site)) (i : Fin 2) :
    DependsOn (mark X i) (box l : Set Site) :=
  fun _ _ e => congrArg₂ (· * ·) (h e) ((spin_local l).support i e)

theorem Axis.marked (a : Axis ν α C) (hl : 1 ≤ l) (hL : 0 ≤ L) (hX : IsScalarProbe X)
    (hs : DependsOn X (box l : Set Site)) (hp : ∀ i, prediction (mark X i) l ≤ L * leg ν l) :
    HasCount ν (mark X 0) (beta ν X) ∧ |beta ν X| ≤ C*L ∧
    ∀ R ≥ l, ∀ i, prediction (mark X i - beta ν X • spin i) R ≤
      C*L * leg ν R * Selection.Observation.Estimate.Single.gain α l R := by
  have hx : Selection.Observation.Estimate.Single.Vector (mark X) := .scalar hX
  obtain ⟨c,hc⟩ := a.fit _ hl _ (mul_nonneg hL (leg_pos a.free _).le) _ hx.colors
    (mark_bound hX.bounded) (mark_support hs) hp
  have h := of_fit (V := mark X) a.free a.gain (mark_bound hX.bounded 0) hc
  have he : beta ν X = c := h.value a.free
  rw [he]
  refine ⟨h,le_of_mul_le_mul_right ?_ (leg_pos a.free l),fun R hr i => ?_⟩
  · rw [mul_assoc]
    exact (hc l le_rfl).1
  refine ((hc R hr).2 i).trans_eq ?_
  have hl' := leg_pos a.free l
  unfold price
  field_simp

theorem Axis.hasCount (a : Axis ν α C) (hX : IsScalarProbe X) :
    HasCount ν (mark X 0) (beta ν X) := by
  obtain ⟨l,hs⟩ := hX.supported
  let r := max 1 l
  have hr : 1 ≤ r := le_max_left ..
  have hu : DependsOn X (box r : Set Site) :=
    hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (le_max_right ..)))
  let D := ∑ i, prediction (mark X i) r
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => prediction_nonneg ..
  have hp := leg_pos a.free r
  refine (a.marked hr (div_nonneg hd hp.le) hX hu (fun i => ?_)).1
  rw [div_mul_cancel₀ _ hp.ne']
  exact Finset.single_le_sum (f := fun i => prediction (mark X i) r)
    (fun _ _ => prediction_nonneg ..) (Finset.mem_univ i)

theorem Axis.beta_sub (a : Axis ν α C) (hX : IsScalarProbe X) (hY : IsScalarProbe Y) :
    beta ν (X-Y) = beta ν X - beta ν Y := by
  have h := (a.hasCount hX).sub (a.hasCount hY) a.free
  have he : mark X 0 - mark Y 0 = mark (X-Y) 0 := (sub_mul X Y _).symm
  rw [he] at h
  exact h.value a.free

theorem Axis.beta_smul (a : Axis ν α C) (hX : IsScalarProbe X) (r : ℝ) :
    beta ν (r • X) = r * beta ν X := by
  have h := (a.hasCount hX).smul r
  have he : r • mark X 0 = mark (r • X) 0 := by
    funext σ
    exact (mul_assoc _ _ _).symm
  rw [he] at h
  exact h.value a.free

theorem Axis.beta_sum {ι : Type*} (a : Axis ν α C) (s : Finset ι) {F : ι → Observable}
    (h : ∀ i ∈ s, IsScalarProbe (F i)) :
    beta ν (∑ i ∈ s, F i) = ∑ i ∈ s, beta ν (F i) := by
  have he := HasCount.sum a.free s (fun i hi => a.hasCount (h i hi))
  simp only [mark,← Finset.sum_mul] at he
  exact he.value a.free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
end
