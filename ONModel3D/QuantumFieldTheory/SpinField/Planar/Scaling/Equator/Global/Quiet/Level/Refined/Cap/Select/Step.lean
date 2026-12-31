module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Location

/-! Retain the spacing witnesses for all the countably many
endpoint regions. They can be used for further vectors after
the physical measurements have been chosen. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Select

open Set Filter
open Loop (patch)
open Loop.Ratio (radius)
open Refined.Cell (envelope)
open Refined.Dyadic (step Decay Original Spaced Choices)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {κ : ℝ} {t : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

def Aligned (κ s : ℝ) (E : Set ℂ) : Prop :=
  ∃ K, Original (envelope κ) E K ∧ ∀ᶠ j in atTop, Spaced K (step s (j+1))

def Selected (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) : Prop :=
  Choices G x t ∧ ∀ z ∈ patch, ∀ n : ℕ, 0 < n → ∀ E, Surface.endpoint (radius z) n E ∨
    E = Physical.arc 0 0 (radius z) → Aligned (radius z) (t z) E

theorem Selected.disk (h : Selected G x t) (hz : z ∈ patch) (j : Location) :
    Aligned (radius z) (t z) (j.disk (radius z)) := by
  apply h.2 z hz 1 one_pos
  cases j
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  exact .inr rfl

theorem select (h : Decay M x Ω) (hk : κ ∈ Ioo (1:ℝ) 2) :
    ∃ s, (s ∈ Ioo (1:ℝ) 2 ∧ Surface.Regular M x Ω κ (step s) ∧
      Surface.Budget M x Ω κ (step s) (Physical.arc 0 0 κ)) ∧
      ∀ n : ℕ, 0 < n → ∀ E, Surface.endpoint κ n E ∨ E = Physical.arc 0 0 κ → Aligned κ s E := by
  let Y := insert (Physical.arc 0 0 κ) {E | ∃ n : ℕ, Surface.endpoint κ n E}
  have hy : Y.Countable := (Surface.countable κ).insert _
  obtain ⟨s,hs,he⟩ := Dyadic.initial (Transverse.Circles.ball 0 (Cell.chart_pos hk)) hy (by
    intro E hE
    rcases mem_insert_iff.mp hE with rfl|⟨_,hh⟩
    · exact Transverse.Circles.arc hk _ _
    exact hh.circles hk)
  have hp := zero_lt_one.trans hs.1
  have hb (E : Set ℂ) (hE : E ∈ Y) : Surface.Budget M x Ω κ (step s) E := by
    obtain ⟨K,hK,hc⟩ := he E hE
    exact Dyadic.budget h hp hk hK hc
  refine ⟨s,⟨hs,⟨Dyadic.tends hp,fun n _ E hE => hb E (.inr ⟨n,hE⟩)⟩,hb _ (.inl rfl)⟩,?_⟩
  intro n _ E hE
  exact he E (hE.elim (fun e => .inr ⟨n,e⟩) Or.inl)

theorem chosen (h : ∀ z ∈ patch, Decay (Table.net G z) x G.vacuum) :
    ∃ t, Selected G x t := by
  classical
  have he := fun (z : ℝ × ℝ) (hz : z ∈ patch) => select (h z hz) (ratio_mem hz)
  let t (z : ℝ × ℝ) := if hz : z ∈ patch then (he z hz).choose else 0
  refine ⟨t,?_,?_⟩
  · intro z hz
    unfold t
    rw [dite_eq_left hz]
    exact (he z hz).choose_spec.1
  intro z hz
  unfold t
  rw [dite_eq_left hz]
  exact (he z hz).choose_spec.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Select
