module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The corner combination of an arbitrary start box with arbitrary far
ends. It is additive in the start box. Moving one far end changes it by
a signed sum of four mixed differences across the gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function StatisticalMechanics
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- The open box between the near ends x and the far ends t. In the
direction j the far end lies above if e j holds and below otherwise. -/
def span (e : Fin 3 → Bool) (x t : Site) : Finset Site :=
  cuboid (fun j => if e j then x j else t j) fun j => if e j then t j else x j

/-- The near ends chosen by h among the two ends of the start box. -/
def ends (e h : Fin 3 → Bool) (l r : Site) : Site := fun j => if h j = e j then r j else l j

/-- The corner combination of the start box from l to r. -/
def wedge (e : Fin 3 → Bool) (l r t : Site) (σ : Ω) : ℝ :=
  ∑ h : Fin 3 → Bool, sign h * logZ (span e (ends e h l r) t) σ

/-- The far ends of a cell of width s with lower corner l. -/
def reach (s : ℕ) (e : Fin 3 → Bool) (l : Site) : Site :=
  fun j => if e j then l j + 2*s else l j - s

theorem corner_wedge (s : ℕ) (e : Fin 3 → Bool) (l : Site) (σ : Ω) :
    corner s e l σ = wedge e l (fun j => l j + s) (reach s e l) σ := by
  unfold corner wedge sign
  refine sum_congr rfl fun h _ => ?_
  refine congrArg (_ * logZ · σ) (congrArg₂ cuboid (funext fun j => ?_) (funext fun j => ?_)) <;>
    cases he : e j <;> cases hh : h j <;> simp [edge,ends,reach,he,hh]

theorem sum_pairs (j : Fin 3) (F : (Fin 3 → Bool) → ℝ) :
    ∑ h, F h = ∑ h with h j = false, (F h + F (update h j true)) := by
  rw [← sum_filter_add_sum_filter_not univ (fun h : Fin 3 → Bool => h j = false),sum_add_distrib]
  refine congrArg (_ + ·) (sum_nbij' (fun h => update h j false) (fun h => update h j true)
    ?_ ?_ ?_ ?_ ?_)
  · exact fun h _ => mem_filter.mpr ⟨mem_univ _,update_self ..⟩
  · exact fun h _ => mem_filter.mpr ⟨mem_univ _,by simp⟩
  · intro h hh
    have : h j = true := by simpa using (mem_filter.mp hh).2
    rw [update_idem,← this,update_eq_self]
  · intro h hh
    rw [update_idem,← (mem_filter.mp hh).2,update_eq_self]
  · intro h hh
    have : h j = true := by simpa using (mem_filter.mp hh).2
    rw [update_idem,← this,update_eq_self]

theorem sign_update {h : Fin 3 → Bool} {j : Fin 3} (hj : h j = false) :
    sign (update h j true) = -sign h := by
  unfold sign
  rw [← mul_prod_erase univ _ (mem_univ j),← mul_prod_erase univ (fun i => if h i then (-1:ℝ) else 1)
    (mem_univ j),update_self,hj]
  have he : ∏ i ∈ univ.erase j, (if update h j true i then (-1:ℝ) else 1) =
      ∏ i ∈ univ.erase j, if h i then (-1:ℝ) else 1 :=
    prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  rw [he]
  simp

/-- The combination as a difference in one direction. -/
theorem wedge_axis (e : Fin 3 → Bool) (l r t : Site) (j : Fin 3) (σ : Ω) :
    wedge e l r t σ = ∑ h with h j = false, sign h * ((if e j then 1 else -1) *
      (logZ (span e (update (ends e h l r) j (l j)) t) σ -
        logZ (span e (update (ends e h l r) j (r j)) t) σ)) := by
  rw [wedge,sum_pairs j]
  refine sum_congr rfl fun h hh => ?_
  have hj := (mem_filter.mp hh).2
  have h₁ : ends e (update h j true) l r = update (ends e h l r) j (if e j then r j else l j) := by
    funext i
    by_cases hi : i = j
    · subst i
      cases he : e j <;> simp [ends,he]
    · simp [ends,update_of_ne hi]
  have h₂ : ends e h l r = update (ends e h l r) j (if e j then l j else r j) := by
    funext i
    by_cases hi : i = j
    · subst i
      cases he : e j <;> simp [ends,he,hj]
    · simp [update_of_ne hi]
  rw [sign_update hj,h₁]
  conv_lhs => enter [1,2,1,2]; rw [h₂]
  cases he : e j
  · simp only [Bool.false_eq_true,ite_false]
    ring
  · simp only [ite_true]
    ring

/-- The start box can be cut in one direction. -/
theorem wedge_split (e : Fin 3 → Bool) (l r t : Site) (j : Fin 3) (a : ℤ) (σ : Ω) :
    wedge e l r t σ = wedge e l (update r j a) t σ + wedge e (update l j a) r t σ := by
  rw [wedge_axis e l r t j,wedge_axis e l (update r j a) t j,wedge_axis e (update l j a) r t j,
    ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have h₁ (x : ℤ) : update (ends e h l (update r j a)) j x = update (ends e h l r) j x := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [ends,update_of_ne hi]
  have h₂ (x : ℤ) : update (ends e h (update l j a) r) j x = update (ends e h l r) j x := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [ends,update_of_ne hi]
  simp only [h₁,h₂,update_self]
  ring

theorem cuboid_low {a b : Site} {j : Fin 3} {c : ℤ} (hc : a j ≤ c) :
    cuboid a b \ (cuboid a b).filter (fun x => x j ≤ c) = cuboid (update a j c) b := by
  ext x
  simp only [cuboid,mem_sdiff,mem_filter,Fintype.mem_piFinset,mem_Ioo]
  constructor
  · rintro ⟨h,hn⟩ i
    by_cases hi : i = j
    · subst i
      rw [update_self]
      exact ⟨not_le.mp fun hh => hn ⟨h,hh⟩,(h j).2⟩
    · rw [update_of_ne hi]
      exact h i
  · intro h
    have hj := h j
    rw [update_self] at hj
    refine ⟨fun i => ?_,fun hn => by omega⟩
    by_cases hi : i = j
    · subst i
      exact ⟨by omega,hj.2⟩
    · have := h i
      rwa [update_of_ne hi] at this

theorem cuboid_high {a b : Site} {j : Fin 3} {d : ℤ} (hd : d ≤ b j) :
    cuboid a b \ (cuboid a b).filter (fun x => d ≤ x j) = cuboid a (update b j d) := by
  ext x
  simp only [cuboid,mem_sdiff,mem_filter,Fintype.mem_piFinset,mem_Ioo]
  constructor
  · rintro ⟨h,hn⟩ i
    by_cases hi : i = j
    · subst i
      rw [update_self]
      exact ⟨(h j).1,not_le.mp fun hh => hn ⟨h,hh⟩⟩
    · rw [update_of_ne hi]
      exact h i
  · intro h
    have hj := h j
    rw [update_self] at hj
    refine ⟨fun i => ?_,fun hn => by omega⟩
    by_cases hi : i = j
    · subst i
      exact ⟨hj.1,by omega⟩
    · have := h i
      rwa [update_of_ne hi] at this

/-- The mixed difference between the two outer parts of a box. -/
def across (a b : Site) (j : Fin 3) (c d : ℤ) (σ : Ω) : ℝ :=
  mixed (cuboid a b) ((cuboid a b).filter fun x => x j ≤ c) ((cuboid a b).filter fun x => d ≤ x j) σ

theorem across_eq {a b : Site} {j : Fin 3} {c d : ℤ} (hc : a j ≤ c) (hd : d ≤ b j) (σ : Ω) :
    across a b j c d σ = logZ (cuboid a b) σ - logZ (cuboid (update a j c) b) σ -
      logZ (cuboid a (update b j d)) σ + logZ (cuboid (update a j c) (update b j d)) σ := by
  have h : cuboid a b \ ((cuboid a b).filter (fun x => x j ≤ c) ∪
      (cuboid a b).filter fun x => d ≤ x j) = cuboid (update a j c) (update b j d) := by
    rw [← cuboid_high (a := update a j c) hd,← cuboid_low hc]
    ext x
    simp only [mem_sdiff,mem_union,mem_filter]
    tauto
  rw [across,mixed,cuboid_low hc,cuboid_high hd,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
