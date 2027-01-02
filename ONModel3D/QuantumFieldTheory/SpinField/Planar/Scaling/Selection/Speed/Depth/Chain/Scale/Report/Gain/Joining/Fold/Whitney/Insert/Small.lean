module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Window
import Mathlib.Tactic.Positivity

/-! Use exactly the common lower box from the measured geometry to rebase each unscaled insertion. Its finite product is normalized only for the bounded test. -/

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

open Lag.Panel (scaled panel_scalar product_bound)
open Actual.Ancestor.Advance (panel_read)
open Actual.Ancestor.Shift.Scale (radius)
open Finset
variable {σ : Type*} {l : Filter σ} {t j : σ → ℕ} {M b : ℕ}
    {δ : ℕ → X} {L : σ → List Signal.Mark}

open scoped Topology

theorem small (hw : PositiveScale g w) (hn : Tendsto (· + 1) g g)
    (ht : Tendsto t l g) (he : Lag.Panel.Rebased g w id d δ)
    (hfits : ∀ᶠ u in l, Fits w S b (t u) (j u) (L u)) (i : I) :
    Small l (w ∘ t) (δ ∘ t) (fun u => amount d mark (t u) (j u) (L u) i)
      (fun u => amount d mark (t u+1) (j u) (L u) i) := by
  obtain ⟨z,hz,a,ha,rfl⟩ := factor_mark mark
  intro M
  filter_upwards [he b 3 (M+1)] with k hk
  have hp := measured_sum d a z k
  have hx := (hw.zero.const_mul (z^b)).eventually_le_const (by simp : z^b*0 < 1)
  filter_upwards [ht.eventually hk,hfits,ht.eventually hp,(hn.comp ht).eventually hp,
    ht.eventually hw.pos,ht.eventually hx] with u hs hu hp hp' hv h₁ x hxx
  obtain ⟨hl,h₂,h₃,n,h₄,hN,hN',hj,hi⟩ := hu
  dsimp only [Function.comp_apply] at hp' ⊢
  rw [hp' _ hN' hj hi i x,hp _ hN hj hi i _,← mul_sub,norm_mul,Real.norm_eq_abs,
    abs_of_pos (pow_pos (zero_lt_one.trans_le hz) _),Real.norm_eq_abs]
  let T := univ.image fun r : Survey.Index (L u) => ((L u).get r).1
  have hT : T.card ≤ b := card_image_le.trans (by
    simpa only [card_univ,Survey.Index,Fintype.card_fin] using hl)
  have hr := hs n h₄ hN hN' hj h₂ h₃ T hT hi (product (j u) (L u) a)
    (Lag.Panel.product_bound a ha) x hxx i
  refine (mul_le_mul_of_nonneg_left hr (pow_nonneg (zero_le_one.trans hz) _)).trans ?_
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hv.le _)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hl) hv.le).trans h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
