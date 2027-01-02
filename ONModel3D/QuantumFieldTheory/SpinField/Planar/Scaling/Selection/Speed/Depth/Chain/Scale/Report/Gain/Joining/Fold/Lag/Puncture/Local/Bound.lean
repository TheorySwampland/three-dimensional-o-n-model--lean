module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Rule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one common budget for the ambient law, terminal determinant tests, raw marks and all exterior subwords. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {p : List Signal.Mark} {q : ℕ → ℤ → Letters A} {x : X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {ν : State} {β : Group3 →* Equiv.Perm A} {α C C₀ C₁ H M B γ ξ : ℝ}
local notation "Y₀" => shell m g (thickness 4 j)
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "G₀" => Profile.test U s (-(j:ℤ))

omit [MeasurableSingletonClass A] in
set_option maxHeartbeats 1800000 in
theorem Rates.ready (ht : Rates l N P F b K g mark q U α C H)
    (h : Strip.Estimates l N K U) (hb : Survey.Broad l N U)
    (B₀ n k A₀ : ℕ) (τ : ℝ) :
    ∃ d, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
      ∀ x, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
        Measured K g mark (q s (-(j:ℤ))) U s j k x (Contact.marks b t j u) H ∧
        ∀ h₀ : Baseline U s (-(j:ℤ)), ∀ S ⊆ box (Probe.size B₀ j),
        ∃ E, Precision H τ n k A₀ j E ∧
          Condition.Rule (TreeJet.table h₀ S x) K B₀ j k (exp (E*j)^2) := by
  obtain ⟨C',_,hC'⟩ := Condition.uniform h hb B₀ k
  obtain ⟨E,hE,hp⟩ := precision C' H τ n k A₀
  obtain ⟨d₀,hh⟩ := eventually_atTop.mp hp
  obtain ⟨d₁,h₁⟩ := ht k
  obtain ⟨d₂,h₂⟩ := (later_iff (l := l) (T := N)
    (f := fun s j => ∀ h₀ : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      ∀ S ⊆ box (Probe.size B₀ j), Condition.Rule (TreeJet.table h₀ S x) K B₀ j k
        (exp ((E+E)*j)))).mp (hC' _ hE)
  refine ⟨max d₀ (max d₁ d₂),?_⟩
  filter_upwards [h₁,h₂] with s h₁ h₂ t hs j hj hd x hx u hu
  refine ⟨h₁ t hs j hj (by omega) x hx u hu,fun h₀ S hS => ⟨E,hh j (by omega),?_⟩⟩
  rw [sq,← Real.exp_add,← add_mul]
  exact h₂ j (mem_Icc.mpr ⟨by omega,(mem_Icc.mp hj).2⟩) h₀ x hx S hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
