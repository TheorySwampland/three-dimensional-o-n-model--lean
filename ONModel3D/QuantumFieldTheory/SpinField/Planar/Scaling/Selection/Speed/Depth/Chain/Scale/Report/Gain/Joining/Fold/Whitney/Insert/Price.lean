module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The lower marked support has only a polynomial number of sites. Its original measured price therefore costs an arbitrarily small exponent at each prescribed order. -/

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

open Meet.Weight (Room)
open Chain.Scale.Report (layers)
open Real (exp)
open scoped Topology

variable {T : ℕ → ℕ} {A₀ : ℕ → ℝ}

theorem Fits.card {b : ℕ} (h : Fits w S b t j u)
    (h₃ : 3 ≤ window w t) (hb : (b:ℝ) ≤ window w t) :
    ((sites j u).card:ℝ) ≤ window w t ^ 15 := by
  have hj : window w t ≤ (j:ℝ) := by
    have he := h.2.1
    rw [Nat.cast_pow] at he
    nlinarith only [he,h₃,Nat.cast_nonneg (α := ℝ) j]
  have hl : b ≤ j := Nat.cast_le.mp (hb.trans hj)
  have hn : 3 ≤ j := by exact_mod_cast h₃.trans hj
  refine (Nat.cast_le.mpr (Lag.Base.sites_card hn (h.1.trans hl))).trans ?_
  rw [show (10:ℕ) = 2*5 from rfl,pow_mul,Nat.cast_pow,show (15:ℕ) = 3*5 from rfl,pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h.2.2.1 _

theorem sparse (hw : PositiveScale g w) (hT : Room g w A₀ T)
    (hu : Trace.Source g T v.K (layers Z) U)
    (hb : ∀ t, Baseline U t 0)
    (hq : ∀ t V a, Selection.Path.origin (U 0 V a t) = entries (Z t) V a)
    (hs : ∀ k, ∀ᶠ t in g, SameLaw p U t k) (i : I) (k b : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ ≥ (0:ℝ), ∀ᶠ t in g, ∀ j u, Fits w S b t j u →
      ∀ x, ‖x‖ ≤ 1 → |coeff k (raw d mark u t j i x)| ≤ C₀ * exp (ε*window w t) := by
  obtain ⟨K,hK,hm⟩ := Expense.marker_bound mark
  obtain ⟨D₀,hD,hc⟩ := column d i k
  refine ⟨2*K^b*(((k:ℝ)+1)*D₀),by positivity,?_⟩
  have hp := Transfer.sparse_price hw hT hu p.positive v.interior b 15 k 2 (half_pos hε)
  filter_upwards [hw.window_top.eventually_ge_atTop 3,hw.window_top.eventually_ge_atTop (b:ℝ),
    hs k,hc,hp] with t h₃ hL hh hC hp j u h x hx
  obtain ⟨n,hn,_,_,_,hi⟩ := h.2.2.2
  have he : (table (hb t) (sites j u) x).price (Kernel.reveal id) k 2 ≤
      exp (ε/2*window w t)^2 := by
    rw [TreeJet.table_price]
    let Y : Kernel (↥(sites j u) → A) (↥(sites j u) → A) := Kernel.reveal id
    have hv : 0 ≤ window w t := le_trans (by norm_num) h₃
    exact (hp 0 (by simp only [Int.natAbs_zero,Nat.cast_zero]; positivity)
      _ (hi.trans (Critical.Cut.box_subset hn)) (h.card u h₃ hL) Y.prob Y.privateLaw x hx).trans
      (le_self_pow₀ (Real.one_le_exp_iff.mpr (by positivity)) (by decide))
  refine (charge d mark u hh (hb t) (hq t) i x (Real.exp_pos _).le hK hm h.1 he
    (hC x hx j)).trans_eq ?_
  rw [sq,← Real.exp_add,← add_mul,add_halves]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
