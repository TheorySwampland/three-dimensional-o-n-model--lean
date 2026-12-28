module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Enter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Sweep

/-! Tests of the actual positive-field path at one radius. A bound
on the individual fields is only needed in the sampled cube. At fixed
radius the intact diagonal supplies the test without any hypotheses on
the long endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Ring.Patch (magnet)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : Bridge.Graph V E) (p : V → Site) (P : Site → V) (x : V) (S : Finset V)
    (β K : ℝ) (s r : ℕ)

def Trial : Prop :=
  ∀ z ∈ zone s r, ∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ f : ℝ, 0 < f → f ≤ level β r →
    (∀ y, p y-z ∈ box (3*r) → magnet g y S t ≤ f) →
    (reach (ghost g S ht) 1 (some x) none (target p z r)).toReal * level β r ^ 2 ≤
      K * (row g P x z (3*r) / (box (3*r)).card) * f

variable {g p P x S β K s r} {D : ℕ} {z : Site}

theorem zone_mem (hz : z ∈ zone s r) {v : Site} (hv : v ∈ box (3*r)) :
    z+v ∈ box (3*s) := by
  have hu := (Finset.mem_filter.mp hz).2.2
  have h := mem_box_norm.mp hv
  rw [mem_box_norm]
  push_cast at h ⊢
  exact (norm_add_le _ _).trans ((add_le_add le_rfl h).trans hu)

theorem trial_finite (hP : ∀ y, p y ∈ box (3*s) → P (p y) = y)
    (hK : ((box (3*r)).card:ℝ) * level β r ^ 2 ≤ K) :
    Trial g p P x S β K s r := by
  intro z hz t ht f hf _ hm
  let G := ghost g S ht
  let F (v : Site) := some (P (z+v))
  have hT (j : Option V) (hj : target p z r j) : j ≠ none ∧ ∃ v ∈ box (3*r), F v = j := by
    cases j with
    | none => exact False.elim hj
    | some y =>
      have hv : p y-z ∈ box (3*r) := Cut.box_subset (show r ≤ 3*r by omega) hj
      have hu := zone_mem hz hv
      have hc : z + (p y-z) = p y := by abel
      rw [hc] at hu
      refine ⟨by simp, p y-z, hv,?_⟩
      unfold F
      rw [hc,hP y hu]
  have he (j : Option V) (hj : target p z r j) : response G 1 j none ≤ f := by
    cases j with
    | none => exact False.elim hj
    | some y =>
      rw [response_ghost]
      exact hm y (Cut.box_subset (show r ≤ 3*r by omega) hj)
  have hd : ∀ i : Option V, i ≠ none → erase i = 1 := by
    rintro (_|y) h
    · exact (h rfl).elim
    rfl
  have h := reach_basic G (a := some x) erase_nonneg erase_le hd (box (3*r)) F hT hf.le he
  have heq (v : Site) : response G erase (some x) (F v) = response g 1 x (P (z+v)) := by
    have he' := response_erase g S ht 1 x (P (z+v))
    rw [mul_one,show (1 : Option V → ℝ) ∘ some = 1 from rfl] at he'
    exact he'
  simp_rw [heq] at h
  have hv : 0 < ((box (3*r)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have hr := row_nonneg g P x z (3*r)
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
  change f * row g P x z (3*r) * level β r ^ 2 ≤ _
  calc
    _ = (((box (3*r)).card:ℝ) * level β r ^ 2) *
        (row g P x z (3*r) / (box (3*r)).card) * f := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (div_nonneg hr hv.le)) hf.le

omit [DecidableEq V] in
theorem sum_row (g : Bridge.Graph V E) (P : Site → V) (x : V) (r : ℕ)
    (hd : 3*s ≤ D) :
    (∑ z ∈ zone s r, row g P x z (3*r) / (box (3*r)).card) ≤
      ∑ y ∈ box D, response g 1 x (P y) := by
  have h (v : Site) (hv : v ∈ box (3*r)) :
      (∑ z ∈ zone s r, response g 1 x (P (z+v))) ≤ ∑ y ∈ box D, response g 1 x (P y) := by
    refine Finset.sum_le_sum_of_injOn (fun z => z+v) (fun _ _ _ _ he => add_right_cancel he)
      ?_ (fun _ _ => le_rfl) (fun _ _ _ => response_nonneg ..)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact Cut.box_subset hd (zone_mem hz hv)
  have hc : 0 < ((box (3*r)).card:ℝ) := by rw [Pressure.box_card]; positivity
  unfold row
  rw [← Finset.sum_div,Finset.sum_comm,div_le_iff₀ hc,mul_comm _ ((box (3*r)).card:ℝ)]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
