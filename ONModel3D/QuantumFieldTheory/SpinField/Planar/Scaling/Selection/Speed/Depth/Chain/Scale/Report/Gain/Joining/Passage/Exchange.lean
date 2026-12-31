module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Paired

/-! Exchange uses both raw energies but returns the increment
of the averaged fields. Thus the current stationary input and
its next raw output give one constant trajectory in the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (NormLE Schedule Charged)
open Carrier.Tier (Route Slim)
open Real (exp)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k M C₀ L₀ k₀ : ℕ} {K₀ c₀ d D c C κ : ℝ} {K : Channel (width m) A}
    {r : Route A (Word A m)} {μ : Schedule} {l : Filter ℕ} {z : ℕ → Letters A}
    {hz : ∀ i, Trace.Strict (z i)} {W : ∀ i, Hilbert (z i)}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)
open Feedback (summed)

variable {β : Group3 →* Equiv.Perm A}

open MeasureTheory
open Carrier.Spin.Drive (Side Along Prepared Exchange Coarsened)
open Carrier.Tier (Respects)

variable {hκ : 0 < κ} {f : ℕ → ∀ j, Word A j → ℝ} {w : ℕ → ℝ}
    {q : ℕ → ℤ → Letters A} {g : ℕ → ℤ → ∀ j, Word A j → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ η : ℝ} {hc : Meet.Mixing.Interior K}

theorem Paired.side (h : Paired β K hκ μ r l z f) (w : ℕ → ℝ) :
    Side β l w (fun i _ => z i) (fun i _ => f i) := by
  obtain ⟨_,_,_,_,ht⟩ := h 1 le_rfl
  refine ⟨ht.mono fun _ hi _ => hi.top.homogeneous,?_,?_⟩
  · intro k hk
    obtain ⟨d,hd,D,hD,hu⟩ := h k hk
    exact ⟨d,hd,D,hD,fun _ => hu.mono fun _ hi _ _ =>
      ⟨hi.top.symmetric,hi.top.calibrated.decays⟩⟩
  intro k hk
  obtain ⟨d,hd,D,hD,hu⟩ := h k hk
  exact ⟨d,hd,D,hD,fun _ => hu.mono fun _ hi _ _ => hi.base.calibrated⟩

theorem Paired.source (hp : Paired β K hκ μ r l z f) (h : Exchange ν η)
    (hr : r.kernel = Meet.Terminal.rule hc 0) (hk : Respects β K) (hκ' : κ ≤ 1) (hδ : δ ≤ η)
    (hq : Prepared β K hκ μ r l w q g)
    (hu : Along l w (fun n j => Coarsened ν hc κ δ (q n j) (q n (j+1)))) :
    Spin.Drive.Source β K l w (fun i _ => z i) q (fun i _ => f i) g := by
  refine ⟨hp.side w,hq.side,?_⟩
  intro k hk' n hn
  obtain ⟨I,hI,hx⟩ := h hc r hr β hk κ hκ hκ' k n hk' hn
  obtain ⟨d₀,hd₀,D₀,hD₀,hf⟩ := hp I hI
  obtain ⟨d₁,hd₁,D₁,_,hg⟩ := hq.stage I hI
  obtain ⟨J,hJ,e,he,b,hb,u,hx⟩ := hx (min d₀ d₁) (lt_min hd₀ hd₁)
    (max D₀ D₁) (hD₀.trans_le (le_max_left _ _))
  refine ⟨J,hJ,e,he,b,hb,u,?_⟩
  intro a
  obtain ⟨C,hC,ε,hε,hx⟩ := hx a
  refine ⟨C,hC,ε,hε,fun B => ?_⟩
  filter_upwards [hf,hg B,hu B] with i hf hg hu j hj
  have h₁ := hf.mono (min_le_left d₀ d₁) (le_max_left D₀ D₁)
  have h₂ := (hg j hj).mono (min_le_right d₀ d₁) (le_max_right D₀ D₁)
  obtain ⟨L,P,O,hP,hO,heq⟩ := hu j hj
  have hc' := hx μ _ _ _ _ _ _ _ _ h₁.base h₁.top h₂.base h₂.top h₁.push h₂.push
    h₁.screen h₁.charged h₂.charged P O hδ hP hO heq
  rw [average_twice] at hc'
  exact hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
