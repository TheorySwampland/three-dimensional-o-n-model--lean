module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Account

/-! Take the original two limits without changing the simultaneous trial. Its single normalization is paid once on the full product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded reading moment)
open Precision.Portion (Moment)
open Growth.Private (Volume)
open Reference Reflect.Readout
open scoped Classical Topology

variable {A U I : Type} [Fintype A] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {v : Volume ν A U m} {n i : ℕ} {R : I → Set (QFTInfra.Foundation.Point 2)}
    {κ δ r : ℝ}

open Carrier
open Carrier.Contact (Words)
open Recovery.Letter (Word)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : I → Finset Site} {g : I → (Site → A) → ℝ} {S : Finset Site}
    {Y : (Site → A) → ℝ} {q : Letters A} {p : ℕ → Letters A}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Carrier.Balance (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
variable [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m₀ j j₀ L₀ N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {o : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Carrier.Balance.Track A o J b G} {β : Group3 →* Equiv.Perm A}
    {p₀ : Letters (Word A m)} {ι : Type} {l : Filter ι} [l.NeBot]
    {κ₀ κ₁ d E H ε : ℝ} {z : Calibration.Series β hc N H}
    {f : Experiment.Family ι A ν m}
    (h : Experiment.Supply l f t z s j₀ j L₀ κ₀ κ₁ ε d E p₀)

open Real (exp)

def Financed [Fintype I] (v : Volume ν A U m) (i n : ℕ)
    (R : I → Set (QFTInfra.Foundation.Point 2)) (κ δ e : ℝ) : Prop :=
  ∀ (T : I → Finset Site) (f : I → (Site → A) → ℝ),
    (∀ j, (T j : Set Site) ⊆ Division.center n ⁻¹' R j) →
    (∀ j, Reads (T j) (f j)) →
      ∃ u : Volume ν A U m, Agrees v u i (univ.biUnion T) ∧
        Nonempty (Account u κ δ e (fun j => probe u i (f j)))

variable [Fintype I] {e : ℝ}

theorem charge (hw : Words atTop h.process.law q)
    (h₀ : 0 ≤ e) (hk : 0 < κ) (hd : 0 < δ) (hr : 0 < r) (hu : r ≤ 1)
    (he : 3*δ ≤ r^4)
    (hp : ∀ᶠ i in atTop, ∀ᶠ u in l, Financed (f.volume t u) i n R κ δ e) :
    Finite q n R (κ*δ/2) (exp e * (2*r)^Fintype.card I) := by
  intro T g ht hg hg'
  have hq' i := (sequence hw (hg i)).eventually_lt_const
    ((hg' i).trans_lt (half_lt_self (mul_pos hk hd)))
  have h₁ := group hg univ
  refine le_of_tendsto (sequence hw h₁) ?_
  filter_upwards [hp,eventually_all.mpr hq'] with i hi hi'
  have h₂ j := (at_volume h i (hg j)).eventually_lt_const (hi' j)
  refine le_of_tendsto (at_volume h i h₁) ?_
  filter_upwards [hi,eventually_all.mpr h₂] with u hh ho
  obtain ⟨v,hv,⟨P⟩⟩ := hh T g ht hg
  rw [hv _ h₁,← card_univ]
  refine P.bound h₀ hk hd hr hu he (fun j => ?_) univ
  have ht' : T j ⊆ univ.biUnion T := subset_biUnion_of_mem T (mem_univ j)
  exact (hv _ ((hg j).extend ht')).symm.trans_le (ho j).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
