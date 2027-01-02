module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Decompose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Apply the true column residual and the marked tail bound to the original summed field, without quotienting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Neighbor (Position)
open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}


open Placement (pair_eq transfer nonlinear_eq move_bound eq_defect)
open MeasureTheory

variable {V : Fields X Z} {T : Laws A X S} {ξ : X} {J : ℕ}

variable (h : Position l g y R j q Z x) (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)
    (b : Column g R β hc hκ hz hh D hN hs ξ Y F V T)


open Exact (Local Normal Evolves)
open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Residual (scale_slice time_limit)
open scoped RealInnerProductSpace

local notation "H₀" => Placement.field hκ hz Y R j y x n
local notation "H₁" => Placement.field hκ hz V R j y x n
local notation "Q₁" => Perturb.branch hc hκ hz Y F V T R j y x n

open NonGaussian
open Actual.Update (Layers)
open Actual.Update.Ring (Step)
open Exact (term total)
open Actual.Overlap (Setting)
open Residual (absorb_nat)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η B : ℝ} {k : ℕ}
    (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)

omit [Nonempty A] in
theorem difference {r : Letters A} {Y : ℕ → Layers A} {V : Layers A} {d D : ℝ}
    (h : ∀ i ∈ range n, Converges r (Y i) (summed r (Y i)))
    (hu : Converges r V (summed r V))
    (hd : Decays r (2*k) d D ((∑ i ∈ range n, Y i)-V)) :
    Source.Bound r k d D ((∑ i ∈ range n, summed r (Y i))-summed r V) := by
  refine ⟨_,hd,?_⟩
  have he : Converges r ((∑ i ∈ range n, Y i)-V)
      ((∑ i ∈ range n, summed r (Y i))-summed r V) := by
    refine ((hasSum_sum h).sub hu).congr_fun fun j => ?_
    simp only [Pi.sub_apply,Finset.sum_apply,← Meet.Correction.expand_apply,map_sum,map_sub]
  exact he.tsum_eq

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]

include h z b hr he ht

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4096 in
theorem forward_error (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s))
    {j₀ : ℕ} (hn : j₀ < n) :
    Evolves hc hκ l y hq hq' n j₀ H₀ H₁ := by
  intro k hk B hB
  have hU := placed h (fun i => (z.stage i).tame z.built) n
  have hV := placed h b.tame n
  have hs : ∀ᶠ s in slice l y B, Step ν hc (q s) (q (after s)) η := by
    filter_upwards [h.interior B,h.letters B hB,h.following B hB,
      (time_limit l y B).eventually (h.tends.eventually ht)] with s hi hl hf ht
    rw [hl,hf]
    exact ht _ hi.upper
  have h₁ := (eventually_all_finset (range n)).mpr fun i _ =>
    term_sum (hκ := hκ) (hq := hq) h.scale he hs (hU.lower h.scale (by decide)) hV hB i
  have h₂ := Perturb.branch_sum (n := n) h z b hr he ht hB
  obtain ⟨a,ha,h₃⟩ := Perturb.priced (hh := hh) (hz := hz) (Y := V) h hq hq' n n hB
    (fun s x i t => (Perturb.column hc hκ (hz s) (Y s x) (F s x) (V s x) (T s x) i n t).1)
    (Perturb.boundary z b hr he ht n (by omega) k hk)
  obtain ⟨c,hc',h₄⟩ := layer_error h z b hr he ht hq (by omega : 2 ≤ 2*k) hB n
  refine ⟨min a c,lt_min ha hc',?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,absorb_nat (scale_slice h.scale B) hn 2] with s h₁ h₂ h₃ h₄ hy ht
  have hw := (difference (n := n)
    (Y := fun i => forward hc (positive (hq s) hκ) (q (after s)) (i+1) (H₀ s) (H₁ s))
    h₁ h₂ h₄).scale (-1)
  rw [abs_neg,abs_one,one_mul,neg_one_smul] at hw
  have hv := ((h₃ ht).mono le_rfl (min_le_left a c) le_rfl).add
    (hw.mono le_rfl (min_le_right a c) le_rfl) (by omega) (lt_min ha hc')
  rw [two_mul] at hy
  convert hv.mono le_rfl le_rfl hy using 1
  unfold total Exact.term Perturb.branch
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
