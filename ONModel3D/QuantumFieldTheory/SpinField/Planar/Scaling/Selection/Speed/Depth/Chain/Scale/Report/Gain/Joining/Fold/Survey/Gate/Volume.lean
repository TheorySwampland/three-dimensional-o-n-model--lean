module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Table

/-! First take the finite-volume limit at a fixed layer. Only after that limit is the layer sent to infinity. -/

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

theorem at_volume (i : ℕ) (hf : Reads S Y) :
    Tendsto (fun u => ∫ x, probe (f.volume t u) i Y x ∂(f.volume t u).weight.law)
      l (𝓝 (expect (h.process.law i) Y)) := by
  obtain ⟨N,hN⟩ := (eventually_subset_box S).exists
  have he := hf.table hN
  rw [← he.gross_eq]
  exact (h.evolution.path.cylinder i (box N) (fun x => Y (Carrier.extend x))).congr fun u =>
    (at_trial (f.volume t u) i he).symm

variable [Fintype I]

theorem finite (hw : Words atTop h.process.law q)
    (hk : 0 < κ) (hd : 0 < δ) (hr : 0 < r) (hu : r ≤ 1)
    (he : 3*δ ≤ r^4)
    (hp : ∀ᶠ i in atTop, ∀ᶠ u in l, Paid (f.volume t u) i n R κ δ) :
    Finite q n R (κ*δ/2) ((2*r)^Fintype.card I) := by
  intro T g ht hg hg'
  have h₀ i := (sequence hw (hg i)).eventually_lt_const
    ((hg' i).trans_lt (half_lt_self (mul_pos hk hd)))
  have h₁ := group hg univ
  refine le_of_tendsto (sequence hw h₁) ?_
  filter_upwards [hp,eventually_all.mpr h₀] with i hi hi'
  have h₂ j := (at_volume h i (hg j)).eventually_lt_const (hi' j)
  refine le_of_tendsto (at_volume h i h₁) ?_
  filter_upwards [hi,eventually_all.mpr h₂] with u hh ho
  obtain ⟨v,hv,⟨P⟩⟩ := hh T g ht hg
  rw [hv _ h₁,← card_univ]
  refine P.bound hk hd hr hu he (fun j => ?_) univ
  have ht' : T j ⊆ univ.biUnion T := subset_biUnion_of_mem T (mem_univ j)
  exact (hv _ ((hg j).extend ht')).symm.trans_le (ho j).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
