module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Window
import Mathlib.Tactic.Positivity

/-! The common cutoff precedes the choice of logarithmic depth. It applies to all ready multisets on every retained graph at that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Flow.Frame κ} {m g s j k r : ℕ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {R : ℕ → F.Tone → ℝ}
    {α ε Z C C₀ C₁ C₂ L c H M B σ : ℝ}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℤ → Letters A}
local notation "Y" => fun j => Entry.thin m g j
open Meet (PositiveScale depth window)
open Meet.Weight (Room)
open Meet.Taylor (table)

variable [FiniteDimensional ℝ X]
    {w : ℕ → ℝ}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {b₀ k₀ n : ℕ}


open Density.Transfer (extent)

def Localized (l : Filter ℕ) (w : ℕ → ℝ)
    (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (T : ℕ → List Signal.Mark → Profile.Panel A)
    (F : Flow.Frame κ) (b : Book κ) (α : ℝ) (b₀ : ℕ) :=
  ∀ k B M : ℕ, ∃ L : ℕ, ∀ᶠ D in atTop, ∀ᶠ s in l,
    let j := depth w D s
    ∃ n : ℕ, extent b₀ j ≤ n ∧ n ≤ extent L j ∧
      ∀ t, F.size t ≤ B*window w s → ∀ u, Ready α t j u →
      ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        testNorm k 1 (pulse (T j (marks b t j u)) (Profile.test U s (-(j:ℤ))) x
          (Density.error U s j (V s j) x y (box n))) ≤ exp (-(M:ℝ)*j)

theorem localized (hw : PositiveScale l w) (hr : Room l w P N)
    (hist : Whitney.Mark.History K g F b α C) (hC : 1 ≤ C)
    (hp : Propagates K g mark q U l F b P N α C) (h : Cylinder q U V l N)
    (hb₀ : Layout.budget m 1 ≤ b₀) :
    Localized l w U V (fun j => Survey.panel K ((Y) j) mark) F b α b₀ := by
  intro k B M
  obtain ⟨L,hL⟩ := uniform_cut hw hr hist hp h k M hb₀
  refine ⟨L,?_⟩
  filter_upwards [eventually_ge_atTop 1,Meet.Weight.valid hC hw B] with D hD hstart
  filter_upwards [hL,inside hw D hD,hr.interior D,hstart,hr.graphs B]
    with s hs hlow hhigh ht hsize
  obtain ⟨n,hn,hn',hh⟩ := hs _ (mem_Icc.mpr ⟨hlow,hhigh⟩)
  exact ⟨n,hn,hn',fun t hu => hh t (hu.trans hsize) (ht _ hu)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
