module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Layers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Build
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The actual overlays already include all levels of their distance
coordinates that can cut the chart. Every lifted band therefore has
a geometric representative with at most two circular boundaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section

open Set Metric
open Refined.Cell (tile code index Resolves pack algebra anchor envelope)
open Refined.Refinement (live mem_live forget lift up)
open Refined.Valuation (Grid Strips)
open Refined.Boundary (band keep Slot Window)

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {V A B E F U : Set ℂ} {z c : ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {S T X Y : Finset (Finset ι)} {i : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {a b r s u : ℝ} {n m : ℕ}

variable {p q : Grid (Finset ι)} {h : Strips (Finset ι)} {k : ℕ}

open Refined.Reading (Labels overlay Line axisCenter lineDisk)
open scoped Classical
open Refined.Refinement (Extends)
open Refined.Cell (sheets strip anchor_mem)

variable {j : ι → κ}

def Radials (V : Set ℂ) (D : ι → Set ℂ) (s : ℝ) : Prop :=
  ∀ c, Axis c → ∀ k : ℕ, Resolves V D (V ∩ ball c (k*s))

theorem axis_norm (h : Axis c) : ‖c‖ ≤ 6 := by
  rcases h with rfl|rfl|rfl <;> norm_num [norm_mul]

theorem axis_index (h : Axis c) : ∃ i : Fin 3, axisCenter i = c := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by simp [axisCenter]⟩
  · exact ⟨1,by simp [axisCenter]⟩
  exact ⟨2,by norm_num [axisCenter]⟩

theorem radial {K : Finset ℂ} (h : Cell.Chart M (envelope u) (overlay n u s K))
    (hu : u ∈ Ioo (1:ℝ) 2) (hs : 0 < s) : Radials (envelope u) (overlay n u s K) s := by
  intro c hc k
  cases k with
  | zero =>
    simpa using (empty (envelope u) (overlay n u s K)).resolves
  | succ k =>
    by_cases hk : k < ⌊12/s⌋₊+1
    · obtain ⟨i,rfl⟩ := axis_index hc
      let j : Labels n s K := .inr (.inr (i,⟨k,hk⟩))
      rw [Nat.cast_succ]
      exact h.resolves j
    have hl : ⌊12/s⌋₊ < k.succ := by omega
    have hd := (div_lt_iff₀ hs).mp ((Nat.floor_lt (by positivity : 0 ≤ 12/s)).mp hl)
    have hi : envelope u ⊆ ball c (k.succ*s) := by
      intro z hz
      have h₁ := mem_ball_zero_iff.mp hz
      rw [mem_ball,dist_eq_norm]
      unfold Cell.chartRadius at h₁
      linarith only [hd,h₁,hu.2,norm_sub_le z c,axis_norm hc]
    rw [inter_eq_self_of_subset_left hi]
    exact (full h.open_base _).resolves

theorem radial_layers (e : Extends M V D L j) (hr : Radials V D s) (hs : 0 < s)
    (hd : s = a ∨ s = b) (hc : Axis c) :
    Layers V L E a b (Refinement.up (strip (tile V D) c s) (forget j)) := by
  intro k
  have d := hr c hc k
  have q := e.resolves d
  refine ⟨_,⟨q,?_⟩,Support.clip hc hs hd k⟩
  intro i hi
  obtain ⟨z,hz⟩ := mem_live.mp hi
  have h₁ := e.subset i hz
  have h₂ := anchor_mem (show (tile V D (forget j i)).Nonempty from ⟨z,h₁⟩)
  rw [q.mem hz,← d.mem h₁,d.mem h₂,Strips.below,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,Refinement.up,Function.comp_apply,strip,Cell.label,Set.mem_inter_iff,
    h₂.1,mem_ball,Nat.floor_lt (div_nonneg dist_nonneg hs.le),div_lt_iff₀ hs]

theorem radial_grid (e : Extends M (envelope u) D L j) (hr : Radials (envelope u) D s)
    (hs : 0 < s) (hd : s = a ∨ s = b) :
    Lines (envelope u) L E a b (lift (sheets u s D) (forget j)) :=
  ⟨radial_layers e hr hs hd (.inl rfl),radial_layers e hr hs hd (.inr (.inl rfl)),
    radial_layers e hr hs hd (.inr (.inr rfl))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section
