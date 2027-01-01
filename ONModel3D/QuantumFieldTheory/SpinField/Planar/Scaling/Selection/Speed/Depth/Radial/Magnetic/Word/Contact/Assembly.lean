module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Adjacent

/-! The only geometric whole-table input is the estimate on
the cut tree. Ordinary magnetic words supply all degree, size,
measurability and endpoint fields of the same factor family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Filter Finset WordJet PowerSeries Real
open Meet.Weight (start)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {A : ℕ → ℝ} {N : ℕ → ℕ}
    {L j k : ℕ} {H K M ε δ c C : ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {R : ℕ → F.Tone → ℝ}

variable (h : Ordinary l F b A N p R ε C K c)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer)
    (hb : ∀ t : F.Tone, (b.scheme (form t)).Bounded L H)

variable {G : Arm.Rate}

def Trees (l : Filter ℕ) (F : Flow.Frame κ) (b : Book κ)
    (A : ℕ → ℝ) (N : ℕ → ℕ) (p : ℕ → ℕ → List Signal.Mark → X → Direction)
    (G : Arm.Rate) :=
  ∀ k, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ H : ℝ, ∀ η > (0:ℝ), ∃ J : ℕ,
    ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), J ≤ j →
      ∀ x, ‖x‖ ≤ 1 → G.Trial F k j t η c H (Short.read b.unit b.base b.left b.right p s j t x)

include h hA hB hm in
theorem Ordinary.factors (hp : ∀ s j w, Arm.Graded (p s j w))
    (ht : Trees l F b A N p G)
    (hn : ∀ D ≥ (1:ℝ), ∀ᶠ s in l, Meet.Weight.start D (A s) ≤ N s) :
    ∃ D ≥ C, Factors l F b.base b.inner b.outer A N
      (Short.slot b.unit b.base b.left b.right p) R G D := by
  obtain ⟨L,H,hb⟩ := Cut.scheme_bound b.base b.inner b.outer
  have hw (t : F.Tone) : (b.scheme (form t)).Bounded L H := hb _
  obtain ⟨D,hD,hr⟩ := h.room hA hB hm L H
  let K₀ := ceiling K (Cut.Wall.feeAt κ L H K)
  have h₀ : 1 ≤ K₀ := h.size.trans (ceiling_bounds ..).1
  exact ⟨D,hD,hr.one,.of_forall fun s t _ j _ v =>
    Short.graded_slot b.unit b.base b.left b.right hp s j t v,
    fun k => .of_forall fun s j _ x _ =>
      Short.measurable_read b.unit b.base b.left b.right hA hB p (A s) D s j k x,
    ⟨K₀,h₀,fun k η he => h.coarse hw hD hr k he⟩,
    ⟨K₀,h₀,c,h.decay,h.actual hw hD hr (hn D hr.one)⟩,
    h.successive hw hD hr,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
