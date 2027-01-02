module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Envelope
import Mathlib.Tactic.Positivity

/-! Control the true lower insertion by the cost of its sparse cylinder and the genuine second moment of the incoming column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Lag (sites core product)
open Lag.Panel (localWords field)
open Actual.Ancestor.Insert (pair)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)

local notation "G₀" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "W₀" => fun t => localWords (Meet.Reading.Sample.law ((Q₀) t)) (G₀ t)

open TreeJet (table Baseline Kernel)
open Lag.Align (Through)
open Lag.Panel (coefficient_mul)
open Finset
open Relay.Truncate (center_cost from_envelope)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance (crop_zero)
variable {j t k : ℕ} {U : ℤ → Reference.Expansion ℕ A X}

omit [FiniteDimensional ℝ X] in
theorem column (i : I) (k : ℕ) :
    ∃ C₀ ≥ (0:ℝ), ∀ᶠ t in g, ∀ x, ‖x‖ ≤ 1 → ∀ j,
      Potential.Posterior.Envelope (Z t) k 2 C₀ (fun v => field d t j v i x) := by
  obtain ⟨_,_,h⟩ := Cell.bundle p.series (d.solved i) k 2 le_rfl
  obtain ⟨C₀,hC,h₀⟩ := h 1 one_pos
  refine ⟨C₀,by positivity,?_⟩
  filter_upwards [h₀,p.geometry.positions] with t hs ht x hx j
  have hh := (hs x hx (p.R t) (by omega) (j^2)).1
  have he : p.q t (p.R t) = Z t := congrArg Z ht
  change Potential.Posterior.Envelope (Z t) k 2 _
    (Cell.value hκ p.lower (d.columnAt (B i)) t x (p.R t) (j^2))
  rw [d.columnAt_basis,← he]
  refine hh.mono le_rfl (by decide) ?_
  simp [Meet.Green.discount]

theorem charge {M D₀ K : ℝ} {b : ℕ} (h : SameLaw p U t k) (hb : Baseline U t 0)
    (hq : ∀ V a, Selection.Path.origin (U 0 V a t) = entries (Z t) V a)
    (i : I) (x : X) (hM : 0 ≤ M) (hK : 1 ≤ K) (hm : ∀ i a, |mark i a| ≤ K)
    (hu : u.length ≤ b)
    (hs : (table hb (sites j u) x).price (Kernel.reveal id) k 2 ≤ M^2)
    (hv : Potential.Posterior.Envelope (Z t) k 2 D₀ (fun a => field d t j a i x)) :
    |coeff k (raw d mark u t j i x)| ≤ 2*M^2*K^b*(((k:ℝ)+1)*D₀) := by
  have hz : StatisticalMechanics.move 0 (box (j^2)) ⊆ sites j u := by
    rw [Tier.move_zero]
    exact Lag.central j u
  let T := table hb (sites j u) x
  have ht (a) : T.base a = entries (Z t) (sites j u) a :=
    (TreeJet.origin _ _).trans (hq _ _)
  have hc := from_envelope (positive (p.hz t) hκ) (p.hh t) ht hz (by decide : 0 < 2) hv
  rw [crop_zero (Lag.central j u)] at hc
  have hp (a) : testNorm k 1 ((C ∘ product j u mark) a) ≤ K^b := by
    rw [Function.comp_apply,testNorm,radius_C,realNorm_eq,product,abs_prod]
    refine (prod_le_prod₀ (g := fun _ => K) (fun _ _ => abs_nonneg _) fun _ _ => hm _ _).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ hK hu
  have hh := center_cost hM hs hc (pow_nonneg (zero_le_one.trans hK) b) hp
  rw [Relay.center_read] at hh
  rw [raw,h.pair hb]
  refine le_trans ?_ hh
  simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using!
    coeff_le_radius realNorm k 1 le_rfl (pair T.law (product j u mark)
      ((fun a => field d t j a i x) ∘ core j u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
