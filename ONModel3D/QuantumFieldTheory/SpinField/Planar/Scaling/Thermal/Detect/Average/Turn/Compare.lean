module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
import Mathlib.Tactic.Linarith

/-! The validity check at a level can see which centers have arrived
there, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset MeasureTheory Scale UniqueCFT.Entropy
open Trial.Magnetic (Entry)
open Trial.Substitute (Comparison)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {i : ℕ} {H : Finset Trial.Magnetic.Entry → ℝ} {P D : Finset Trial.Magnetic.Entry} {e : ℝ}

def Adapted (i : ℕ) (G : Set (t.Stops U)) : Prop :=
  ∀ z z' : t.Stops U, (∀ j ≤ i, t.alive j z = t.alive j z') → (z ∈ G ↔ z' ∈ G)

def Local (ω : t.Ω U) (i : ℕ) (G : Set (t.Stops U))
    (H : Finset Trial.Magnetic.Entry → ℝ) (P D : Finset Trial.Magnetic.Entry) (e : ℝ) : Prop :=
  ∀ S ⊆ t.selected ω, ∀ b ∈ t.selected ω, b ∉ S →
    ∀ z ∈ G, b ∈ t.alive i z →
      Trial.Substitute.Comparison H P (D ∪ t.other ω i S z b) (t.exactAt ω b i)
        (t.trialAt ω b i) (t.exactAt ω b (i+1)) (t.continuation i) e

def masked (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (G : Set (t.Stops U))
    (H : Finset Trial.Magnetic.Entry → ℝ) (P D : Finset Trial.Magnetic.Entry) (z : t.Stops U) :=
  G.indicator (fun _ => cmi H P D (t.stage ω i S z)) z

variable {G : Set (t.Stops U)} (ω : t.Ω U) {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

private theorem current (hg : t.Adapted i G) (b : ↥(t.B U)) (z : t.Stops U)
    {j l : t.StopIndex} (hj : i ≤ j.val) (hl : i ≤ l.val) :
    Function.update z b j ∈ G ↔ Function.update z b l ∈ G := by
  refine hg _ _ fun n hn => ?_
  ext a
  rw [mem_alive,mem_alive]
  by_cases he : a = b
  · subst a
    rw [Function.update_self,Function.update_self]
    exact iff_of_true (hn.trans hj) (hn.trans hl)
  rw [Function.update_of_ne he,Function.update_of_ne he]

private theorem joint {E A B Z : Finset Trial.Magnetic.Entry} {p : ℝ}
    (h : Trial.Substitute.Comparison H P (D ∪ E) A B Z p e) :
    cmi H P D (E ∪ A) ≤ (1-p)*cmi H P D (E ∪ B) + p*cmi H P D (E ∪ Z) + e := by
  rw [cmi_chain,cmi_chain,cmi_chain]
  unfold Trial.Substitute.Comparison at h
  linarith only [h]

theorem compare (hi : i < t.f) (hg : t.Adapted i G) (hs : S ⊆ t.selected ω)
    (hb : b ∈ t.selected ω) (hu : b ∉ S) (he : 0 ≤ e)
    (hc : t.Local ω i G H P D e) (z : t.Stops U) :
    (∫ j, t.masked ω i S G H P D (Function.update z b j) ∂t.firstExit.toMeasure) ≤
      (∫ j, t.masked ω i (insert b S) G H P D (Function.update z b j) ∂t.firstExit.toMeasure) +
        t.survival i * e := by
  let j₀ : t.StopIndex := ⟨i,by omega⟩
  let z₀ := Function.update z b j₀
  let F (A : Finset Trial.Magnetic.Entry) := G.indicator
    (fun _ => cmi H P D (t.other ω i S z b ∪ A)) z₀
  have ha (j : t.StopIndex) (hj : i ≤ j.val) (x : ℝ) :
      G.indicator (fun _ => x) (Function.update z b j) = G.indicator (fun _ => x) z₀ := by
    have hh := t.current hg b z hj (l := j₀) le_rfl
    by_cases h : z₀ ∈ G
    · rw [Set.indicator_of_mem (hh.mpr h),Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem (mt hh.mp h),Set.indicator_of_notMem h]
  refine t.split hi _ _ (u := F (t.exactAt ω b i)) (v := F (t.trialAt ω b i))
    (w := F (t.exactAt ω b (i+1))) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [masked,masked,t.before ω hb hu,t.after ω hb,response,ite_eq_left hj,
      response,ite_eq_left (Nat.lt_succ_of_lt hj)]
  · intro j hj
    rw [masked,t.before ω hb hu,response,ite_eq_right (not_lt.mpr hj)]
    exact ha j hj _
  · intro j hj
    rw [masked,t.after ω hb,response,ite_eq_left (by omega : j.val < i+1),hj]
    exact ha j hj.ge _
  · intro j hj
    rw [masked,t.after ω hb,response,ite_eq_right (not_lt.mpr hj)]
    exact ha j hj.le _
  by_cases hz : z₀ ∈ G
  · have hj : b ∈ t.alive i z₀ := (t.mem_alive ..).mpr (by
      rw [show z₀ = Function.update z b j₀ from rfl,Function.update_self])
    have h := hc S hs b hb hu z₀ hz hj
    rw [show z₀ = Function.update z b j₀ from rfl,t.other_update] at h
    simp only [F,Set.indicator_of_mem hz]
    exact joint h
  simpa only [F,Set.indicator_of_notMem hz,mul_zero,add_zero,zero_add] using he

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale UniqueCFT.Entropy
open Trial.Magnetic (Entry)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {i : ℕ} {H : Finset Trial.Magnetic.Entry → ℝ} {P D : Finset Trial.Magnetic.Entry} {e J : ℝ}
    {G : Set (t.Stops U)} (ω : t.Ω U) {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

def work (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (G : Set (t.Stops U))
    (H : Finset Trial.Magnetic.Entry → ℝ) (P D : Finset Trial.Magnetic.Entry) :=
  ∫ z, t.masked ω i S G H P D z ∂t.exits U

theorem one_block (hi : i < t.f) (hg : t.Adapted i G) (hs : S ⊆ t.selected ω)
    (hb : b ∈ t.selected ω) (hu : b ∉ S) (he : 0 ≤ e)
    (hc : t.Local ω i G H P D e) :
    t.work ω i S G H P D ≤ t.work ω i (insert b S) G H P D + t.survival i * e := by
  have h := t.compare ω hi hg hs hb hu he hc
  have hm := integral_mono (μ := t.exits U) Integrable.of_finite Integrable.of_finite h
  rw [integral_add .of_finite .of_finite,integral_const,probReal_univ,one_smul,
    t.redraw_exit b (t.masked ω i S G H P D),
    t.redraw_exit b (t.masked ω i (insert b S) G H P D)] at hm
  exact hm

theorem update_set (hi : i < t.f) (hg : t.Adapted i G) (he : 0 ≤ e)
    (hc : t.Local ω i G H P D e) (hs : S ⊆ t.selected ω) :
    t.work ω i ∅ G H P D ≤ t.work ω i S G H P D + S.card * (t.survival i * e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    obtain ⟨hb',hs⟩ := insert_subset_iff.mp hs
    refine (ih hs).trans ?_
    rw [card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one]
    linarith only [t.one_block ω hi hg hs hb' hb he hc]

def value (ω : t.Ω U) (H : Finset Trial.Magnetic.Entry → ℝ) (P D : Finset Trial.Magnetic.Entry)
    (i : ℕ) (z : t.Stops U) := cmi H P D (t.stage ω i ∅ z)

private theorem start_le (h : ∀ z, t.value ω H P D i z ≤ J) :
    (∫ z, t.value ω H P D i z ∂t.exits U) ≤
      t.work ω i ∅ G H P D + (t.exits U).real Gᶜ * J := by
  have hp (z : t.Stops U) : t.value ω H P D i z ≤
      t.masked ω i ∅ G H P D z + Gᶜ.indicator (fun _ => J) z := by
    unfold masked
    by_cases hz : z ∈ G
    · rw [Set.indicator_of_mem hz,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),add_zero]
      exact le_rfl
    rw [Set.indicator_of_notMem hz,Set.indicator_of_mem hz,zero_add]
    exact h z
  have hh := integral_mono (μ := t.exits U) Integrable.of_finite Integrable.of_finite hp
  rw [integral_add .of_finite .of_finite,
    integral_indicator (Set.to_countable Gᶜ).measurableSet,setIntegral_const,smul_eq_mul] at hh
  exact hh

private theorem finish_le (h : ∀ z, 0 ≤ t.value ω H P D (i+1) z) :
    t.work ω i (t.selected ω) G H P D ≤ ∫ z, t.value ω H P D (i+1) z ∂t.exits U := by
  refine integral_mono .of_finite .of_finite (fun z => ?_)
  unfold masked
  by_cases hz : z ∈ G
  · rw [Set.indicator_of_mem hz,t.advance]
    exact le_rfl
  rw [Set.indicator_of_notMem hz]
  exact h z

theorem level (hi : i < t.f) (hg : t.Adapted i G) (he : 0 ≤ e)
    (hc : t.Local ω i G H P D e)
    (h₀ : ∀ z, t.value ω H P D i z ≤ J) (h₁ : ∀ z, 0 ≤ t.value ω H P D (i+1) z) :
    (∫ z, t.value ω H P D i z ∂t.exits U) ≤
      (∫ z, t.value ω H P D (i+1) z ∂t.exits U) +
      (t.exits U).real Gᶜ * J + ((t.B U).card:ℝ) * t.survival i * e := by
  have h : ((t.selected ω).card:ℝ) ≤ (t.B U).card := by
    exact_mod_cast (card_le_univ (t.selected ω)).trans_eq (Fintype.card_coe _)
  have ht := mul_le_mul_of_nonneg_right h (mul_nonneg (t.survival_pos i).le he)
  linarith only [ht,t.start_le ω (G := G) h₀,t.update_set ω hi hg he hc (Subset.refl _),
    t.finish_le ω (G := G) h₁]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
