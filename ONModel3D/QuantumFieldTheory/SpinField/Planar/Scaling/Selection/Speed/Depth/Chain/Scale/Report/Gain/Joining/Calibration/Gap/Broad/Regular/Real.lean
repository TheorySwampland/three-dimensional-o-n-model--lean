module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Uniform

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Regular.Output

/-! Preserve continuity of the released residual.
 Collect the calibrated representative from all phases on the
same neighbourhood, with one bound on the edit and one decay rate
for the centered output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset Function Filter
open Slot (Room scale Mass)
open Letter.Period.Magnetic
open Report (tile Step vacuum)
open Acceleration.Menu (Signal)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Eliminate (low)
open Ready (Phase Paid scaled_norm)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] [Nonempty A] [Fintype κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {u v₀ t d σ Δ p K D α H : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X : High.Supply κ Q Δ p d u η) {m M N l L w j n : ℕ}
local notation "E" => Mass X.F u
local notation "Z" => Table.Map X.F.Tone × (A → E)
local notation "ρ" => X.F.ratio.val^d

variable (S : Step X.F u Δ σ m A Θ) {B : Bands X.F m M N u}
    {b : Buffer X.F m u v₀ t} {c : Reference.Channel (width m) A}

theorem regular_result (hM : 1 ≤ M) (hl₀ : 1 ≤ l) (hc : Meet.Mixing.Interior c) (hs : S.weights.Realizes c S.mark S.r)
    (hC : 2 ≤ S.clearance) (hr : 0 ≤ S.r) (ht : t < 1/2) (hrt : S.r ≤ t)
    (hσ : B.fraction + u ≤ 1) (h₀ : S.r + (tile X.F m M).val < u)
    (d₀ : Signal A X.F u Δ σ) (hop : S.op = d₀.R) (hm : S.mark = d₀.mark)
    (hη : S.η = η) (hd : 0 ≤ d) (hk : 0 ≤ K) (hl : l + (N-M) + 2 ≤ L)
    (D₀ : ℕ → ℝ) (U : A → E) (hbase : S.op.base = X.base)
    (hD : S.Estimate D α) (hH : 0 < H) (hΔ : Δ ≤ 3)
    (hu : ‖(S.scalar S.op.base U,U)‖ ≤ H) :
    ∃ J ≥ (1:ℝ), ∀ᶠ x : Z in 𝓝 (S.op.base,U),
    (∀ a, l ≤ a → a ≤ M → Phase X m w j n a S.r t K (D₀ a) d₀ x) →
    (∑ i, x.2 i = vacuum X.F u η) →
    ∀ t₀ : High.Interpret.Stamp X.h X.m.a X.o x.1, Mark.Similar t₀.L →
    Release.Colors X.h (X.F.put X.o η.width x.1) S x.1 x.2 →
    Regular b X.h (X.F.put X.o η.width x.1) x.2 hc J
      ((4*Bundle.cost A S.C ((allowance X.m ρ K L)^3 * Gap.price S D H α) α) *
        (width m:ℝ)^(Δ-d)) := by
  have he := (add_le_add (le_refl S.r) (mul_le_of_le_one_right
    (tile X.F m M).property.le (show u ≤ 1 by linarith only [X.h.upper]))).trans h₀.le
  obtain ⟨J₀,hJ₀,hp⟩ := passage (Ω := Trial X.F u A m) (w := w) (j := j) (n := n)
    X S B X.h.lower he b hM hl₀ hC hr ht hrt hσ h₀ d₀ hop hm hη hd hk hl D₀ U hbase
  have ha : 0 < allowance X.m ρ K L :=
    zero_lt_one.trans_le ((fee_one X.large.le η (Real.one_le_rpow X.large.le hd) L).trans
      (le_max_left _ _))
  refine ⟨max 1 (Near.fee S J₀),le_max_left _ _,?_⟩
  filter_upwards [hp,Near.corrected (Ω := Trial X.F u A m) (d := d) (r := Local.border m t)
      S hD hH hΔ hu ha hJ₀] with x hx hy hphase hsum t₀ hsim hread
  obtain ⟨g,hg,ht,hb⟩ := hy _ (hx hphase hsum t₀ hsim hread Trial.screen Trial.pad
    Trial.source Trial.centered)
  exact regular_solution b X.h _ x.2 hc S hs g (hg.trans (le_max_right _ _)) ht hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
