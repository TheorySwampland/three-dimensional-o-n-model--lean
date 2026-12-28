module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Chain
import Mathlib.Tactic.Linarith

/-! The validity check at a level can see which centers have arrived
there. Surviving to the next level is still undecided. Consequently the
two branch weights remain exact while that check is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale UniqueCFT.Entropy
open Trial.Magnetic (Entry)
open Trial.Substitute (Comparison)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    {i : ℕ} {H : Finset Entry → ℝ} {P D : Finset Entry} {e : ℝ}

def Adapted (i : ℕ) (G : Set (t.Stops U)) : Prop :=
  ∀ z z' : t.Stops U, (∀ j ≤ i, t.alive j z = t.alive j z') → (z ∈ G ↔ z' ∈ G)

def Local (ω : t.Ω U) (i : ℕ) (G : Set (t.Stops U))
    (H : Finset Entry → ℝ) (P D : Finset Entry) (e : ℝ) : Prop :=
  ∀ S ⊆ t.selected ω, ∀ b ∈ t.selected ω, b ∉ S →
    ∀ z ∈ G, b ∈ t.alive i z →
      Comparison H P (D ∪ t.other ω i S z b) (t.exactAt ω b i)
        (t.trialAt ω b i) (t.exactAt ω b (i+1)) (t.continuation i) e

def masked (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (G : Set (t.Stops U))
    (H : Finset Entry → ℝ) (P D : Finset Entry) (z : t.Stops U) :=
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

private theorem joint {E A B Z : Finset Entry} {p : ℝ}
    (h : Comparison H P (D ∪ E) A B Z p e) :
    cmi H P D (E ∪ A) ≤ (1-p)*cmi H P D (E ∪ B) + p*cmi H P D (E ∪ Z) + e := by
  rw [cmi_chain,cmi_chain,cmi_chain]
  unfold Comparison at h
  linarith only [h]

theorem compare (hi : i < t.f) (hg : t.Adapted i G) (hs : S ⊆ t.selected ω)
    (hb : b ∈ t.selected ω) (hu : b ∉ S) (he : 0 ≤ e)
    (hc : t.Local ω i G H P D e) (z : t.Stops U) :
    (∫ j, t.masked ω i S G H P D (Function.update z b j) ∂t.firstExit.toMeasure) ≤
      (∫ j, t.masked ω i (insert b S) G H P D (Function.update z b j) ∂t.firstExit.toMeasure) +
        t.survival i * e := by
  let j₀ : t.StopIndex := ⟨i,by omega⟩
  let z₀ := Function.update z b j₀
  let F (A : Finset Entry) := G.indicator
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
