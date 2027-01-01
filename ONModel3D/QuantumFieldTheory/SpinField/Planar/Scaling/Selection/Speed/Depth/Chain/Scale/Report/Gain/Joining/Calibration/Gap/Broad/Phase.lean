module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Phase

/-! At a phase between the first admissible menu and the last
admissible slot, the scalar word identities imply an actual probe.
Only finitely many probe prices are needed for one parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset Function Filter
open Slot (Room scale Mass)
open Letter.Period.Magnetic
open Report (tile zone center site site_mem Step Active Mode vacuum)
open Packing (Grid)
open Recovery.Letter (Word)
open Acceleration.Menu (Signal Fits wordGraph)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Eliminate (low)
open Ready (Phase Paid scaled_norm)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] [Fintype κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {u v₀ t d σ Δ p K J : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X : High.Supply κ Q Δ p d u η) {m M N a l q w j n : ℕ}
local notation "E" => Mass X.F u
local notation "Z" => Table.Map X.F.Tone × (A → E)

variable (S : Step X.F u Δ σ m A Θ) (B : Bands X.F m M N u)
    (hu : 1/3 ≤ u) (he : S.r + (tile X.F m M).val*u ≤ u)

variable {Ω : Type*} (b : Buffer X.F m u v₀ t) (s : Active m S.r)
    (v : Fin s.val.card → Mode A) (k : Fin s.val.card)
local notation "Y" => fan S B hu he s v k

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 600000 in
theorem prepared (hM : 1 ≤ M) (hC : 2 ≤ S.clearance) (hr : 0 ≤ S.r) (ht : t < 1/2)
    (hσ : B.fraction + u ≤ 1) (h₀ : S.r + (tile X.F m M).val < u)
    (d₀ : Signal A X.F u Δ σ) (hop : S.op = d₀.R) (hm : S.mark = d₀.mark)
    (C : Screen X.F u Ω) (z : Ω → A) (V : Ω → Children A E m)
    (hv : ∀ ω i, ∑ a, V ω i a = 0) (x : Z) (hU : ∑ i, x.2 i = vacuum X.F u η)
    (hi : Initial.Place.Invariant X.F
      (Flow.value X.F.cost X.F.period_pos (X.F.put X.o η.width x.1) η.width))
    (hR : Release.Colors X.h (X.F.put X.o η.width x.1) S x.1 x.2)
    (D : ℕ → ℝ) (hJ : Paid X S B hu he D J)
    (hp : ∀ a, l ≤ a → a ≤ M → Phase X m w j n a S.r t K (D a) d₀ x) :
    let T := b.table z X.h (X.F.put X.o η.width x.1) C x.2 V hv
    Prepared X Y (tests X b.w hM x.1 C Y (Release.live S s v x.1 x.2) T.base) (Local.border m t) l K J := by
  intro T a c ha hac hc _
  have ha' := hac.le.trans hc
  obtain ⟨hn,q,hy,hq,ho,P,hP,hD,h⟩ := hp a ha ha'
  let f := Column.probe S s k B hu he v hr ht hq a
  refine ⟨q,q-q/2,f,P,hP,fun y => ?_,fun ω => ?_⟩
  · refine (scaled_norm (f.tail y) (P.probe (f.localize y))).trans
      ((mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)).trans (hJ s v k a ha' y))
  have hn₀ : a ≠ 0 := Nat.ne_zero_of_lt hn
  change ∀ y, _ = (C.tests X.h (X.F.put X.o η.width x.1) Y b.w hM (Release.live S s v x.1 x.2) T.base).read ω a (P.J y)
  simp only [Screen.tests,ite_eq_right hn₀]
  apply h
  intro i
  obtain ⟨b₀,hb₀⟩ := ho i
  exact evaluate S s k B hu he v b.b X.h hr ht hq ha' hy hn b₀ hb₀
    d₀ hop hm (z ω) (by linarith only [hC]) hσ h₀ x.2 hU hi hR (C.cover ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
