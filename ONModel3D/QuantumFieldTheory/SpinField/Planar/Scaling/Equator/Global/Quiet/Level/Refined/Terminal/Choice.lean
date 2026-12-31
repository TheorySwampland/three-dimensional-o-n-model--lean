module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Step

/-! Use the same physical scale sequence for countably many auxiliary circular regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Filter
open Loop (patch)
open Loop.Ratio (radius)
open Refined.Cell (envelope)
open Refined.Dyadic (step Decay Original Spaced Choices)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {κ : ℝ} {t : ℝ × ℝ → ℝ} {z : ℝ × ℝ}


open Cap.Select (Selected)
open Transverse (Circles)

def Test (Y : ℝ × ℝ → Set (Set ℂ)) : Prop :=
  ∀ z ∈ patch, (Y z).Countable ∧ ∀ E ∈ Y z, Circles (frontier E)

def Adapted (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (Y : ℝ × ℝ → Set (Set ℂ)) : Prop :=
  Selected G x t ∧ ∀ z ∈ patch, ∀ E ∈ Y z, Cap.Select.Aligned (radius z) (t z) E

variable {Y Z : ℝ × ℝ → Set (Set ℂ)}

theorem Test.union (h : Test Y) (g : Test Z) : Test (fun z => Y z ∪ Z z) :=
  fun z hz => ⟨(h z hz).1.union (g z hz).1, fun E he =>
    he.elim ((h z hz).2 E) ((g z hz).2 E)⟩

theorem Adapted.mono (h : Adapted G x t Z) (he : ∀ z ∈ patch, Y z ⊆ Z z) :
    Adapted G x t Y :=
  ⟨h.1,fun z hz E hE => h.2 z hz E (he z hz hE)⟩

theorem select (h : Decay M x Ω) (hk : κ ∈ Ioo (1:ℝ) 2)
    {Z : Set (Set ℂ)} (hc : Z.Countable) (hc' : ∀ E ∈ Z, Circles (frontier E)) :
    ∃ s, (s ∈ Ioo (1:ℝ) 2 ∧ Surface.Regular M x Ω κ (step s) ∧
      Surface.Budget M x Ω κ (step s) (Physical.arc 0 0 κ)) ∧
      (∀ n : ℕ, 0 < n → ∀ E, Surface.endpoint κ n E ∨ E = Physical.arc 0 0 κ → Cap.Select.Aligned κ s E) ∧
      ∀ E ∈ Z, Cap.Select.Aligned κ s E := by
  let X := insert (Physical.arc 0 0 κ) {E | ∃ n : ℕ, Surface.endpoint κ n E}
  have hy : X.Countable := (Surface.countable κ).insert _
  obtain ⟨s,hs,he⟩ := Dyadic.initial (Circles.ball 0 (Cell.chart_pos hk)) (hy.union hc) (by
    intro E hE
    rcases hE with hE|hE
    · rcases mem_insert_iff.mp hE with rfl|⟨_,hh⟩
      · exact Circles.arc hk _ _
      exact hh.circles hk
    exact hc' E hE)
  have hp := zero_lt_one.trans hs.1
  have hb (E : Set ℂ) (hE : E ∈ X) : Surface.Budget M x Ω κ (step s) E := by
    obtain ⟨K,hK,hc⟩ := he E (.inl hE)
    exact Dyadic.budget h hp hk hK hc
  refine ⟨s,⟨hs,⟨Dyadic.tends hp,fun n _ E hE => hb E (.inr ⟨n,hE⟩)⟩,hb _ (.inl rfl)⟩,?_,
    fun E hE => he E (.inr hE)⟩
  intro n _ E hE
  exact he E (.inl (hE.elim (fun e => .inr ⟨n,e⟩) Or.inl))

theorem chosen (h : ∀ z ∈ patch, Decay (Table.net G z) x G.vacuum) (hy : Test Y) :
    ∃ t, Adapted G x t Y := by
  classical
  have he := fun (z : ℝ × ℝ) (hz : z ∈ patch) =>
    select (h z hz) (ratio_mem hz) (hy z hz).1 (hy z hz).2
  let t (z : ℝ × ℝ) := if hz : z ∈ patch then (he z hz).choose else 0
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · intro z hz
    unfold t
    rw [dite_eq_left hz]
    exact (he z hz).choose_spec.1
  · intro z hz
    unfold t
    rw [dite_eq_left hz]
    exact (he z hz).choose_spec.2.1
  intro z hz
  unfold t
  rw [dite_eq_left hz]
  exact (he z hz).choose_spec.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
