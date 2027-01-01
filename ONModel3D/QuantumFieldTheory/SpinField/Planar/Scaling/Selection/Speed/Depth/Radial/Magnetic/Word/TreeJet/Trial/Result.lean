module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Trial.Allowance

/-! Pass the two real wall estimates to the weighted tree condition in the factor construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}
open Network.Flow.Mark (Book)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {E : ℕ → ℝ} {N : ℕ → ℕ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction} {v : Direction} {α : ℝ}

def Estimates (l : Filter ℕ) (F : Flow.Frame κ) (b : Book κ)
    (E : ℕ → ℝ) (N : ℕ → ℕ) (p : ℕ → ℕ → List Signal.Mark → X → Direction)
    (a : Rate) (L M ε : ℝ) :=
  ∀ k, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ H : ℝ, ∀ α > (0:ℝ), ∃ J : ℕ,
    ∀ᶠ s in l, ∀ t, F.size t ≤ E s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), J ≤ j →
      ∀ x, ‖x‖ ≤ 1 →
        Approximation F a L M ε k j t α (loss H c (F.size t) j)
          (Short.read b.unit b.base b.left b.right p s j t x)

omit [NormedSpace ℝ X] in
theorem Estimates.trees (h : Estimates l F b E N p a L M ε) (hb : Balance a L M ε) :
    Contact.Trees l F b E N p a := by
  intro k
  obtain ⟨D,hD,c,hc,H,ht⟩ := h k
  obtain ⟨D',_,hi⟩ := allowance F hc H L
  refine ⟨max D D',hD.trans (le_max_left ..),c/2,half_pos hc,H,fun α hα => ?_⟩
  obtain ⟨J,hJ⟩ := ht α hα
  refine ⟨J,?_⟩
  filter_upwards [hJ] with s hs t ht j hj hu x hx
  rw [mem_Icc] at hj
  exact (hs t ht j (mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) (le_max_left ..)).trans hj.1,hj.2⟩) hu x hx).trial
    hb hc (hi t j ((Layer.later (F.size_nonneg t) (le_max_right ..)).trans hj.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
