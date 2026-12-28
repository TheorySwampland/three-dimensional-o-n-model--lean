module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition

/-! Arrival on a finite graph. A chart identifies the intact region
with its lattice coordinates. Neither the vertices outside the chart
nor the edge set need to be those of a lattice box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open MeasureTheory NonGaussian Bridge
open Bridge.Prediction (region region_mono)
open Relative.Probe (frame frame_outside)
open Long.Cone.State (place)
open Height.Wave (Space)
open scoped ENNReal

structure Arrival where
  I : Type
  E : Type
  [sites : Fintype I]
  [same : DecidableEq I]
  [bonds : Fintype E]
  graph : Bridge.Graph I E
  loc : I → Site
  P : Site → I
  o : Site
  a : I
  q : I → ℝ

attribute [instance] Arrival.sites Arrival.same Arrival.bonds

def Stage.arrive {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
    (z : Stage I E Ω) (P : Site → I) (o : Site) (x : I) (e : z.Ticket x)
    (q : I → ℝ) : Arrival where
  I := I
  E := E
  graph := z.graph
  loc := z.loc
  P := P
  o := o
  a := e.val.2
  q := q

namespace Arrival

variable (S : Arrival)

def panel (v : ℕ) := Finset.univ.filter (fun i : S.I => S.loc i ∈ frame S.o v)

def row (v : ℕ) : ℝ := ∑ b ∈ S.panel v, response S.graph S.q S.a b

def fine (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (v : ℕ) (r : S.I → ℝ) :=
  ENNReal.ofReal (Chain.harm S.graph (S.panel v) (S.panel v) (Relative.duration ν ρ v) r)

def loss (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (v : ℕ) : ℝ≥0∞ :=
  ∑ b ∈ S.panel v, Marked.total S.graph S.q S.a b (S.fine ν ρ v)

structure Ready (M v : ℕ) : Prop where
  nonneg : 0 ≤ S.q
  upper : S.q ≤ 1
  left : ∀ i, S.loc i ∈ region S.o (M*2^v) → S.P (S.loc i) = i
  right : ∀ x ∈ region S.o (M*2^v), S.loc (S.P x) = x
  clock : ∀ x ∈ region S.o (M*2^v), S.q (S.P x) = 1
  outside : S.loc S.a ∉ region S.o (M*2^v)
  row_pos : 0 < S.row v

def Small (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (v : ℕ) (ε : ℝ) : Prop :=
  S.loss ν ρ v ≤ ENNReal.ofReal (ε * Long.Margin.bulk ν v * S.row v)

def clock (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (w : Space → ℝ)
    (b : S.I) (r : S.I → ℝ) : ℝ :=
  (∑ y, w (place v (S.loc b) (S.loc y)) * (1 - r y)) /
    (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v))

def moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (f w : Space → ℝ) (j : ℕ) : ℝ :=
  (∑ b, f (place v S.o (S.loc b)) *
    ∫ t, S.clock ν v w b (t 0) ^ j ∂Marked.law S.graph S.q S.a b) / S.row v

variable {S} {M v : ℕ}

theorem mem_panel {i : S.I} : i ∈ S.panel v ↔ S.loc i ∈ frame S.o v := by
  simp [panel]

theorem panel_subset (hM : 16 ≤ M) :
    frame S.o v ⊆ region S.o (M*2^v) :=
  (frame_outside S.o v).trans (region_mono _ (Nat.mul_le_mul_right _ hM))

theorem Ready.panel_eq (h : S.Ready M v) (hM : 16 ≤ M) :
    S.panel v = (frame S.o v).image S.P := by
  ext i
  rw [mem_panel,Finset.mem_image]
  exact ⟨fun hi => ⟨_,hi,h.left _ (panel_subset hM hi)⟩,fun ⟨x,hx,he⟩ => by
    rwa [← he,h.right x (panel_subset hM hx)]⟩

theorem Ready.clean (h : S.Ready M v) (hM : 16 ≤ M) (i : S.I) (hi : i ∈ S.panel v) :
    S.q i = 1 := by
  have hx := panel_subset hM (mem_panel.mp hi)
  simpa only [h.left i hx] using h.clock _ hx

theorem Ready.mono {L : ℕ} (h : S.Ready M v) (hl : L ≤ M) : S.Ready L v := by
  have hs := region_mono S.o (Nat.mul_le_mul_right (2^v) hl)
  exact ⟨h.nonneg,h.upper,fun i hi => h.left i (hs hi),fun x hx => h.right x (hs hx),
    fun x hx => h.clock x (hs hx),fun ha => h.outside (hs ha),h.row_pos⟩

theorem Ready.small_mono {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ ε ε' : ℝ}
    (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hs : S.Small ν ρ v ε) (he : ε ≤ ε') : S.Small ν ρ v ε' :=
  hs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Long.Margin.bulk_pos hν v).le) h.row_pos.le))

end Arrival
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
