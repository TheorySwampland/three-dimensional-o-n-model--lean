module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Jet

/-! For the actual column, every coefficient on the enlarged box is close to the translated finite centered prediction with uniform control in the position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Filter Finset Reference MeasureTheory NonGaussian
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair extract)
open Actual.Update.Ring (Step)
open Actual.Jet (point layers following Tame input Fields Laws Solvers Panel curve)
open Actual.Reverse (normAt)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (display crop table_crop)
open Meet.Reading (positive)
open Fold.Potential.Posterior (Envelope)
open Fold.Potential.Center (corrected)
open Fold.Potential (signal Column Screen)
open Word.Arm (Sampling)
open WordJet (Direction)
open Real (exp)
open PowerSeries (coeff)
open Asymptotics
open scoped Classical Topology

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {N m n k a : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {L : ℕ → ℝ}
variable [NormedSpace ℝ X] {D : Detector A X} {hN : D.sites ⊆ box N}
    {u : ∀ n, Sampling X (n+1)}
    (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (hν : IsFreeBoundaryState betaChi ν)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hL : Tendsto L l atTop) (hR : L =o[l] fun s => (R s:ℝ))
open Fold.Potential.Cell (block value predicted predicted_coeff)
local notation "V₀" => Fold.Potential.Center.corrected hκ hq F V
local notation "p₀" => (fun s i => positive (hq s i) hκ)
local notation "U₀" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "Z₀" => (fun s (x : X) i => point hκ (hq s) (V₀ s x) (T s x) i)

set_option maxHeartbeats 900000 in
include b h ht' hL hR in
theorem read (B E : ℝ) (k r : ℕ) (hr : 0 < r) (a : ℕ) (ha : 8 ≤ a) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s →
      ∀ M : ℕ, L s^2 ≤ M → ∀ v ∈ box M,
        ∀ hf : τ (width m • v) (box (combine M m)) ⊆ box (combine (a*M) m),
        ∀ hg : τ v (box M) ⊆ box (a*M),
        Fold.Potential.Posterior.Envelope (q s (i+1)) k r (exp (-(E*L s)))
          (Backward.kernel hc (p₀ s i) (U₀ s x i) (a*M) (Fold.Potential.Cell.block hκ hq V₀ s x i m M ∘ crop hf) -
            Fold.Potential.Cell.predicted hκ hq hc Y V₀ s x i M ∘ crop hg) := by
  have h₁ (d : ℕ) := (b.stage d).tame b.built
  have h₂ (d : ℕ) := Fold.Potential.Cell.tame_input b h d
  have hj (n : ℕ) := jet hν ht' hL hR hκ hq (n := n)
    (fun d _ => h₁ d) (fun d _ => h₂ d) B r hr a ha E
  filter_upwards [(eventually_all_finset (range (k+1))).mpr fun n _ => hj n]
    with s hs x hx i hi M hM v hv hf hg n hn
  have h₃ := hs n (mem_range_succ_iff.mpr hn) x hx i hi M hM v hv hf hg
  refine le_trans (le_of_eq (congrArg (normAt (q s (i+1)) r) ?_)) h₃
  funext z
  rw [Pi.sub_apply,Function.comp_apply,map_sub,predicted_coeff hκ hq hc Y F V₀ T]
  exact expansion_eq hc (p₀ s i) (U₀ s x i) (Z₀ s x i) n hf hg z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
