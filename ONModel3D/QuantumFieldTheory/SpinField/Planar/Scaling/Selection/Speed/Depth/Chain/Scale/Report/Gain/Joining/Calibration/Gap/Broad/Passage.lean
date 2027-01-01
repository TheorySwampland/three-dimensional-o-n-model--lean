module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near.Correct

/-! The sweep carries its geometric charge together with the common
operator budget for the edit. All test words, all designated children
and all centered sources are covered by the same parameters. -/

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
    (X : High.Supply κ Q Δ p d u η) {m M N a l L q w j n : ℕ}
local notation "E" => Mass X.F u
local notation "Z" => Table.Map X.F.Tone × (A → E)
local notation "ρ" => X.F.ratio.val^d

variable (S : Step X.F u Δ σ m A Θ) (B : Bands X.F m M N u)
    (hu : 1/3 ≤ u) (he : S.r + (tile X.F m M).val*u ≤ u)
    {Ω : Type*} (b : Buffer X.F m u v₀ t)

include hu he in
theorem passage (hM : 1 ≤ M) (hl₀ : 1 ≤ l) (hC : 2 ≤ S.clearance) (hr : 0 ≤ S.r) (ht : t < 1/2) (hrt : S.r ≤ t)
    (hσ : B.fraction + u ≤ 1) (h₀ : S.r + (tile X.F m M).val < u)
    (d₀ : Signal A X.F u Δ σ) (hop : S.op = d₀.R) (hm : S.mark = d₀.mark)
    (hη : S.η = η) (hd : 0 ≤ d) (hk : 0 ≤ K) (hl : l + (N-M) + 2 ≤ L)
    (D : ℕ → ℝ) (U : A → E) (hbase : S.op.base = X.base) :
    ∃ J ≥ (0:ℝ), ∀ᶠ x : Z in 𝓝 (S.op.base,U),
    (∀ a, l ≤ a → a ≤ M → Phase X m w j n a S.r t K (D a) d₀ x) →
    (∑ i, x.2 i = vacuum X.F u η) →
    ∀ t₀ : High.Interpret.Stamp X.h X.m.a X.o x.1, Mark.Similar t₀.L →
    Release.Colors X.h (X.F.put X.o η.width x.1) S x.1 x.2 →
    ∀ (C : Screen X.F u Ω) (z : Ω → A) (V : Ω → Children A E m)
      (hv : ∀ ω i, ∑ a, V ω i a = 0),
    ∀ s v k, Near.Passage S (b.table z X.h (X.F.put X.o η.width x.1) C x.2 V hv)
      x (Local.border m t) (allowance X.m ρ K L) d J s v k := by
  obtain ⟨R,hR⟩ := (Ready.price X S B hu he D).exists
  obtain ⟨B₀,hA,hf,hp,hg⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (fee X.F η ρ L)).and
      ((eventually_ge_atTop (R*‖X.m.Q‖ + (X.m.gain+1)*(1+K*‖X.m.Q‖))).and
        (Near.envelope S U (allowance X.m ρ K L))))).exists
  have hv : Tendsto Prod.fst (𝓝 (S.op.base,U)) (𝓝 X.base) := hbase ▸ continuousAt_fst.tendsto
  have hail : ∀ᶠ y in 𝓝 X.base, ∀ s : Active m S.r,
      ∀ t₀ : High.Interpret.Stamp X.h X.m.a X.o y, Mark.Similar t₀.L →
      ∀ (C : Screen X.F u Ω) (Y : Fan X.F m M N s.val.card u)
        (V : Fin s.val.card → E) (D₀ : Ω → Word A m → ℝ),
        Y.b.fraction + u ≤ 1 → ‖Y.x Y.k‖ + (tile X.F m M).val < u →
        (∀ c : Finset (Fin s.val.card), (allowance X.m ρ K L)^c.card *
          ∏ i ∈ c, Y.attached η V i ≤ B₀) →
        Prepared X Y (tests X b.w hM y C Y V D₀) (Local.border m t) l K R →
        Budget.Ledger (tests X b.w hM y C Y V D₀) (Local.border m t) ρ B₀
          (allowance X.m ρ K L) (univ.erase Y.k) Y.bin (Y.attached η V) M N :=
    eventually_all.mpr fun s => supplied X b.w hM hl₀ hd hk hl hA hf hp
  refine ⟨B₀^N,pow_nonneg (zero_le_one.trans hA) _,?_⟩
  filter_upwards [hv.eventually hail,hg] with x hx hy hphase hsum t₀ hsim hread C z V hv s v k
  let Y := fan S B hu he s v k
  let T := b.table z X.h (X.F.put X.o η.width x.1) C x.2 V hv
  let Z₀ := tests X b.w hM x.1 C Y (Release.live S s v x.1 x.2) T.base
  have hi := invariant t₀ hsim
  have hroot : ‖Y.x Y.k‖ + (tile X.F m M).val < u :=
    lt_of_le_of_lt (add_le_add (Column.inner S s k) le_rfl) h₀
  have hb : Y.attached η (Release.live S s v x.1 x.2) = Near.leg S x s v := by
    unfold Near.leg
    rw [hη]
    rfl
  refine ⟨N,M,Y.bin,Z₀,ρ,B₀,le_rfl,?_,?_,fun _ => rfl,fun ω => ?_,fun ω => ?_⟩
  · rw [B.width_eq,← Real.rpow_natCast_mul X.F.ratio.property.le,
      mul_comm (N:ℝ),Real.rpow_mul_natCast X.F.ratio.property.le]
  · rw [← hb]
    refine hx s t₀ hsim C Y _ T.base hσ hroot ?_ ?_
    · rw [hb]
      exact hy s v
    exact prepared X S B hu he b s v k hM hC hr ht hσ h₀ d₀ hop hm C z V hv
      x hsum hi hread D hR hphase
  · exact C.terminal X.h _ Y b.w hM _ T.base ω
  exact b.initial_read S s v k B hu he hrt hM hC hi x.2 hsum hread z C V hv ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
