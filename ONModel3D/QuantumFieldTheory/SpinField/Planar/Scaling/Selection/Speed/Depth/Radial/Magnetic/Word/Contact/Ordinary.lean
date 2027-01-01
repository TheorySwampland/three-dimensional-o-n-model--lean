module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Words

/-! Separate the only ordinary-word estimates needed by the
factor construction. The physical target and all template gates
are fixed before choosing a direction, order or resolution. -/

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

def probe (b : Book κ) (p : ℕ → ℕ → List Signal.Mark → X → Direction)
    (s j : ℕ) (t : F.Tone) (x : X) : Words t → Direction :=
  fun w => Short.ordinary b.unit p s j t w x

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem fill_eq (b : Book κ) (p : ℕ → ℕ → List Signal.Mark → X → Direction)
    (s j : ℕ) (t : F.Tone) (x : X) :
    Short.slot b.unit b.base b.left b.right p s j t x = fill b t (probe b p s j t x) := by
  funext z
  rcases z with _ | ⟨_,_,_,_⟩ <;> rfl

structure Ordinary (l : Filter ℕ) (F : Flow.Frame κ) (b : Book κ)
    (A : ℕ → ℝ) (N : ℕ → ℕ) (p : ℕ → ℕ → List Signal.Mark → X → Direction)
    (R : ℕ → F.Tone → ℝ) (ε C K c : ℝ) : Prop where
  threshold : 1 ≤ C
  size : 1 ≤ K
  decay : 0 < c
  physical : ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
    ∃ r : Realization b t, r.value = R s t ∧
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
        Initial b t ε j r (probe b p s j t x) K (exp (-c*j))
  price : ∀ k, ∀ η > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ᶠ s in l,
    ∀ t, F.size t ≤ A s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
      Controlled t ε j k (probe b p s j t x) K (M * exp (η*j))
  refine : ∀ k, ∃ D ≥ (1:ℝ), ∃ σ > (0:ℝ), ∃ B ≥ (1:ℝ), ∀ᶠ s in l,
    ∀ t, F.size t ≤ A s → ∀ j ∈ Ico (Meet.Weight.start D (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
      ∀ w, Ready ε t j w →
        testNorm k 1 (probe b p s j t x w - probe b p s (j+1) t x w)
          ≤ exp (-(4*σ)*j) * B^(w.card+1)

omit [Fintype κ] [DecidableEq κ] in
theorem ready_next {w : Words t} (h : Ready ε t j w) : Ready ε t (j+1) w :=
  ⟨h.safe,h.length.trans (Nat.le_succ _),fun u hu =>
    ⟨(rpow_le_rpow_of_exponent_le F.period_gt.le
      (by push_cast; linarith : -((j+1:ℕ):ℝ)/3 ≤ -(j:ℝ)/3)).trans (h.units u hu).1,
      (h.units u hu).2⟩,h.positions⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
