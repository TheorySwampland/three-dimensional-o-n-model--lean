module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Transfer
import Mathlib.Tactic.Positivity

/-! Read every finite gauge coordinate on the same diagram window, moving by either sign. The two-atom bound and the original clock are selected before the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Meet.Trajectory (layer)
open Network.Flow (Fit)
open Finset
variable {B G : ℝ} {J : ℕ → ℝ}

open Reconcile
open Meet.Weight (threshold actual start)
open Lag.Ordinary (argument)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Depth (move)
variable [FiniteDimensional ℝ X] {D η μ ε : ℝ} {b : Book κ} {t : F.Tone}
    {V : ℕ → ℕ → List Signal.Mark → X → Direction} {i : ℤ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {L r : ℕ} {δ α c : ℝ} {T : FormalMultilinearSeries ℝ X X}

variable [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1800000 in
theorem readings (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (hF : F.period = width r) (hε : ε ≤ F.protect)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hr : Meet.Trajectory.Growth l (fun s => layer (R s))) (hR : ∀ s, R s 0 = 0)
    (hline : ∀ k, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ Meet.Weight.threshold w J s →
      i.natAbs ≤ actual w J s → ∀ j j' : ℕ, j ≤ actual w J s →
      j' ≤ actual w J (move i s) → (j':ℤ) = j+i →
      Substitution.Common U s j (move i s) j' k (argument R s i))
    (hc : ∀ k, ∃ D ≥ (1:ℝ), ∃ δ > (0:ℝ), ∃ L : ℕ, ∀ᶠ s in l, ∀ t : F.Tone,
      F.size t ≤ Meet.Weight.threshold w J s → ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (actual w J s), L ≤ j →
      Substitution.Controls r k 2 mark U V s j b t ε (exp (-1*j)) (exp (-δ*j)))
    (hm : ∀ k, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone,
      F.size t ≤ Meet.Weight.threshold w J s → ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (actual w J s),
      Moving V b u p s j t k c)
    (o : F.Tables) : Readings l w mark U o u R p (width r) := by
  intro m k M q B
  let t := tone hf hp m q
  obtain ⟨D₀,hD₀,h₀⟩ := ready hf hε
  obtain ⟨D₁,hD₁,δ,hδ,L,h₁⟩ := hc k
  obtain ⟨D₂,hD₂,c,hc,h₂⟩ := hm k
  obtain ⟨η,hη,hη',hη₁,hη₂⟩ := Substitution.small hc hδ
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (Substitution.rate hη hη₁ hη₂)
  let D := max D₀ (max D₁ D₂)
  have hd : 1 ≤ D := hD₀.trans (le_max_left ..)
  let B' := max B (F.size t)
  filter_upwards [Measure.windowed hw hJ hu hn hr B' k M (max 2 (max L L₀)) hd hη
    (show 0 < 4*η by positivity) (h₁.and h₂)] with d hd
  filter_upwards [hd,hline k,hw.large] with s hs hl hw' j i hi x hx n hn'
  have hB := hi.trans (mul_le_mul_of_nonneg_right (le_max_left B (F.size t))
    (zero_le_one.trans hw'))
  have ht : F.size t ≤ B'*window w s :=
    (le_mul_of_one_le_right (F.size_nonneg t) hw').trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hw'))
  obtain ⟨hz,hL,⟨ha,hb⟩,hpr,hμ⟩ := hs i hB _ ht
  let j' := Duration.offset j i
  have hinside (C : ℝ) (h : C ≤ D) :
      j' ∈ Icc (Meet.Weight.start C (F.size t)) (actual w J (move i s)) := mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) h).trans (mem_Icc.mp hz.inside).1,(mem_Icc.mp hz.inside).2⟩
  have ht₀ := h₀ t (unmarked hf hp m q) j' (mem_Icc.mp (hinside D₀ (le_max_left ..))).1
    (show 2 ≤ j' from (le_max_left ..).trans hL)
  have ht₁ := ha t hz.size j' (hinside D₁ ((le_max_left ..).trans (le_max_right ..)))
    ((le_max_left ..).trans ((le_max_right ..).trans hL))
  have ht₂ := hb t hz.size j' (hinside D₂ ((le_max_right ..).trans (le_max_right ..)))
  have hrow := hl i hz.allowed hz.first j j' hz.last (mem_Icc.mp hz.inside).2 hz.time
  exact transfer hf hp o m q hF hz.time hx hn' ht₀ ht₁ hrow
    (Lag.Ordinary.argument_zero hR s i) ht₂ hη hη' hpr
    (hL₀ j' ((le_max_right ..).trans ((le_max_right ..).trans hL)) j' le_rfl) hμ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
