module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Rates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the insertion lattice before selecting the final truncation threshold. Changing the two normalization arrays leaves the allowance unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

def geometry (F : Frame κ) : Frame κ :=
  { F with bound := 0, bound_nonneg := le_rfl }

def dimensions (N : Tuning κ) : Tuning κ :=
  { N with normal := 0, vacuum := 0 }

structure Allowance (F : Frame κ) (N : Tuning κ) (K : ℝ) : Prop where
  layout : Margins F N
  prices : Rates F N (capSize F) K

abbrev Ample (F : Frame κ) (N : Tuning κ) (K : ℝ) : Prop :=
  Allowance (geometry F) (dimensions N) K

theorem Ample.transfer (h : Ample F N K) (hK : 0 ≤ K)
    (normal : Fin 2 → κ → ℝ) (vacuum : κ → ℝ) :
    Ample { F with bound := K, bound_nonneg := hK } { N with normal := normal, vacuum := vacuum } K :=
  h

theorem Ample.bounds (h : Ample F N K) : Rates F N (capSize F) K := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,ht⟩ := h.prices
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,ht⟩

theorem Ample.margins (h : Ample F N K) : Margins F N := by
  obtain ⟨hc,hs,hm,hp,hf,hf',hl,hg⟩ := h.layout
  exact ⟨hc,hs,hm,hp,hf,hf',hl,hg⟩

theorem prepare_from (F : Frame κ) (H : ℕ) :
    ∃ N : Tuning κ, H ≤ N.hollow ∧ N.finer ≠ 0 ∧ F.Soft N ∧
      ∀ᶠ K : ℝ in atTop, Ample F N K := by
  obtain ⟨N,hh,hf,hs,h⟩ := margins F H
  refine ⟨N,hh,hf,hs,?_⟩
  filter_upwards [rates (geometry F) (dimensions N) (capSize (geometry F))] with K hK
  obtain ⟨hc,hs,hm,hp,hf,hf',hl,hg⟩ := h
  exact ⟨⟨hc,hs,hm,hp,hf,hf',hl,hg⟩,hK⟩

theorem prepare (F : Frame κ) :
    ∃ N : Tuning κ, N.finer ≠ 0 ∧ F.Soft N ∧ ∀ᶠ K : ℝ in atTop, Ample F N K := by
  obtain ⟨N,_,hn,hs,h⟩ := prepare_from F 0
  exact ⟨N,hn,hs,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
