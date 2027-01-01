module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Advance

/-! Fix the error threshold before the alphabet. One witness for
the measured response and one physical history then work on both
the shifted trajectory and the constant rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Carrier.Tier (Route)
open Carrier.Balance (Schedule)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open MeasureTheory NonGaussian
open Carrier.Spin.Drive (Backing Exchange Builds)
open Carrier.Tier (Respects)
open Gain.Interior (Available)
open Reflect.Actual (Answers Outcome)
open Reflect.Window (Standing)
open Selection.Meet (PositiveScale)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem both_comparisons {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε₀ > (0:ℝ), ∀ {A I : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Fintype I] {m N : ℕ}
      {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      {J K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
      {η κ δ ε γ₀ : ℝ} {hκ : 0 < κ} {l₀ : Filter ℕ} {w : ℕ → ℝ}
      {φ β : Group3 →* Equiv.Perm A} {μ : Schedule} {r : Route A (Word A m)}
      {q : ℕ → Letters A} {g : ℕ → ∀ j, Word A j → ℝ}
      {E : Detector A X} {v : Letters A} {hfix : J.push v = v} {hh : Homogeneous v}
      {h₀ : ∀ S x, 0 < entries v S x} {hN : E.sites ⊆ box N},
      J = K → φ = β → Builds I φ l₀ q hfix hh h₀ hN γ₀ → 0 < γ₀ → ε ≤ ε₀ →
      Available ν hc ε l₀ w (Report.layers q) → (0:Site) ∉ K.cell → 0 < m →
      PositiveScale l₀ w → Reserve l₀ w → l₀ ≤ atTop →
      Exchange ν η → r.kernel = Meet.Terminal.rule hc 0 → Respects β K → κ ≤ 1 → δ ≤ η →
      Backing β ν hc hκ δ μ r l₀ q g → Answers K β r κ l₀ q g →
      Advances K v l₀ w q E β g ∧ Compares K v β hκ μ r l₀ w q E g := by
  obtain ⟨ε₁,h₁,hp⟩ := Spin.Drive.improve.{0} hν
  obtain ⟨ε₂,h₂,hm⟩ := Spin.Drive.response.{0} hν
  refine ⟨min ε₁ ε₂,lt_min h₁ h₂,?_⟩
  intro A I _ _ _ _ _ m N X _ _ _ J K hc η κ δ ε γ₀ hκ l₀ w φ β μ r q g E v hfix hh h₀ hN
    hJ hφ hbuild hγ hε ha ho hsize hw hr ht hx hk hres hκ' hδ hb ha'
  subst J φ
  have hmove : Spin.Drive.Responds K v β hκ μ r l₀ w q g E :=
    hm hbuild hγ (hε.trans (min_le_right _ _)) ha ho hsize hw hr ht
      hx hk hres hκ' hδ hb
  refine ⟨advances hmove hb ha' hw hr ht,?_⟩
  intro l z f n b α D hl hn h₁' hv hz hq hα hD hs hf
  have hsrc := hf.source hx hk hres hκ' hδ (hb.moving hw hr hl ht 0) (hb.along hw hr hl ht)
  obtain ⟨hu,hnear⟩ := hp hc hbuild hγ (hε.trans (min_le_left _ _))
    (fun L W => (ha L W).filter_mono hl) ho hsize h₁' hv hz hq hw hr hl ht hn hsrc
  exact ⟨⟨hu,(ha' hw hr hl n).2 hα hD hs hnear⟩,hnear⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
