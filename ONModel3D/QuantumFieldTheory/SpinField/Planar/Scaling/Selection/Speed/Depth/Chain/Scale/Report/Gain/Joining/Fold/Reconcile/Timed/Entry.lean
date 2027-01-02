module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Word

/-! Compute each labelled entry with its actual scale. For the empty word the full measured mass is recovered from the local row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed

open Critical Filter Finset Network Reference Real WordJet PowerSeries
open Network.Flow.Mark (Book)
open Contact (Words code fill)
open Magnetic.Word.Geometry (Ready Margin)
open Rebase (price probeAt)
open Magnetic.Word.Layer (chart load)
open Meet.Weight (actual threshold)
open scoped Classical

variable {X κ A : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype κ] [DecidableEq κ]
    {F : Network.Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {m k s j s' l : ℕ} {g : Filter ℕ} {N : ℕ → ℕ} {Z w J : ℕ → ℝ}
    {ε β C D K c H C₀ η μ σ δ : ℝ}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {V : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {T : FormalMultilinearSeries ℝ X X}

local notation "P" => Endpoint.length F + Endpoint.length F

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (Baseline table StableLaw)
open Relay.Layout (Readout domain)

variable [Nonempty A] {B m₁ n i : ℕ} {K₀ : Channel (width m) A} {R₀ ρ r₀ : Spacing}
    {h : Relay.Layout.Context K₀ m₁ j B n 0 R₀ ρ F b ε r₀}
    {f : ℕ → Readout A Direction m m₁ j ρ} {v₀ : ℕ → Readout A ℝ m m₁ j ρ}
    {x : X} {E : ℝ} {hb : Baseline U s (-(j:ℤ))}

local notation "Q₀" => table hb (domain m j) x

open Actual
open Depth (move)
open Duration (offset)
open Reconcile.Projection (words tick)
open Meet (depth)

variable [TopologicalSpace A] [DiscreteTopology A]
    {R : ℕ → FormalMultilinearSeries ℝ X (Meet.Resolvent.Sequence (X × Test.Dual A))}
    {o : F.Tables} {u : Network.Flow.Wide} {h₀ q b₀ M : ℕ}
    {h₁ : Relay.Layout.Context K₀ m₁ j B n 0 R₀ ρ F b ε (Lag.Axis.scale F (0+n*F.long) j)}

def Sampled (w J : ℕ → ℝ) (m k : ℕ) (lab : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (p : ℕ → ℕ → List Signal.Mark → X → Direction) (b : Book κ)
    (ε β : ℝ) (V : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone))
    (R : ℕ → FormalMultilinearSeries ℝ X (Meet.Resolvent.Sequence (X × Test.Dual A)))
    (s j l : ℕ) (v : Network.Flow.Family) (E : ℝ) : Prop :=
  ∀ t : F.Tone, t.val.val = Network.Flow.shrink F.ratio.val F.period F.period_pos v →
    let i := tick F l v
    let j' := offset j i
    (j':ℤ) = j+i ∧ j ≤ 2*j' ∧ (i.natAbs : ℝ) ≤ Meet.Weight.threshold w J s ∧
    i.natAbs ≤ Meet.Weight.actual w J s ∧ j ≤ Meet.Weight.actual w J s ∧
    j' ≤ Meet.Weight.actual w J (move i s) ∧
    Visit m k lab U p b ε β V (move i s) j' j t (Lag.Ordinary.argument R s i) E

set_option maxHeartbeats 2400000 in
theorem entry (hf : Network.Flow.Fit F) (he : F.ends = b.ends)
    {ξ : ℝ} (hp : Network.Flow.Slot.Placement F ξ)
    (hm : Reading h₁ Q₀ f lab U s x k) (hx : ‖x‖ ≤ 1)
    (hr : ∀ s j y z, List.Perm y z → p s j y = p s j z)
    (hb₁ : Line w J U R s k) (hj : j ≤ Meet.Weight.actual w J s)
    (hn : i+(l+1) = n) (hl : h₀ = 0 ∨ h₀ = l+1) (v₀ : ℕ → Readout A ℝ m m₁ j ρ)
    (o : F.Tables) (y z : Fin F.ends.count)
    (hv : Sampled w J m k lab U p b ε u.val V R s j l (F.bridge y z h₀) E)
    (hE : 0 ≤ E) (hq : q ≤ k) :
    |coeff q (Ladder.raw h₁ Q₀ f v₀ i h₀ y z) -
      coeff q (words o u l (Lag.Clock.sample R V s k) x (F.bridge y z h₀))| ≤ E := by
  have hi : i+h₀ ≤ n := by omega
  by_cases hy : (F.bridge y z h₀).1 = 0
  · rw [Ladder.empty h₁ Q₀ f v₀ hf he hi y z hy,Projection.words_empty _ _ _ _ _ hy,
      hb₁.1 j hj hb,map_one (PowerSeries.C (R := ℝ)),sub_self,abs_zero]
    exact hE
  obtain ⟨t,ht⟩ := Projection.exists_tone hy (Book.legal_bridge hf y z h₀)
    (Book.tuned_bridge hp y z h₀)
  obtain ⟨ha,hj',ha',h₀',h₂,h₃,hw⟩ := hv t ht
  have hc := hb₁.2 _ ha' h₀' _ _ h₂ h₃ ha
  have hs := Location.clock_scale F hn (j := j)
    (j' := offset j (tick F l (F.bridge y z h₀)))
    (p := Network.Flow.period F.ratio.val F.period (F.bridge y z h₀))
    (by rw [ha,tick,add_sub_assoc])
  rw [Projection.word_coord o u l s R V x hq ht]
  exact reading hf he hm hx (hr _ _) hw hc hj' hs v₀ hi y z ht q hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed
end
