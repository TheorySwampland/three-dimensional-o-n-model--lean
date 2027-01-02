module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Cost
import Mathlib.Tactic.Linarith

/-! Changing only the observation cutoff in a true normalized covariance costs an arbitrary exponential rate, including the displayed volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Potential.Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm Direction)
open PowerSeries (coeff C)
open Potential
open Actual.Ancestor.Insert (before after)
open Reverse (Test)


variable [FiniteDimensional ℝ X]

local notation "t₀" => fun s => move (-(j s:ℤ)) s

set_option maxHeartbeats 1900000 in
theorem recorded_tail (d : Directions p B) (z : ℝ) {mark : Fin 2 → A → ℝ}
    (hm : ∀ i x, |mark i x| ≤ 1)
    {J : ℕ → ℝ} (hw : Horizon.Wide g l w J (cellScale j) p.R S)
    (k b L P : ℕ) :
    ∀ᶠ s in l, ∀ n : ℕ, (j s+1)^2 ≤ n → n ≤ ⌈exp ((b:ℝ)*j s)⌉₊ →
      ∀ u : List Signal.Mark, sites (j s+1) u ⊆ box n →
      ∀ x, ‖x‖ ≤ 1 → ∀ y : I, ∀ h ≤ k, ∀ a : ℝ,
      |a| * testNorm k 1 (normalized p z mark u ((t₀) s) x) ≤ exp ((L:ℝ)*j s) →
        |a * (coeff h (recorded d (scaled z mark) u ((t₀) s) (j s) y x) -
          coeff h (recorded d (scaled z mark) u ((t₀) s) (j s+1) y x))| ≤ exp (-(P:ℝ)*j s) := by
  obtain ⟨ht,hr⟩ := cell_position hw
  have h₀ := cutoff d ht hw.active hr k (2*b) (2*(P+L))
  have h₁ := p.supply ht hw.active hr (2*b)
  have he : ∀ᶠ t in g, ∀ u : List Signal.Mark, ∀ {j n : ℕ} (hn : n ≤ S t) (hj : j^2 ≤ n)
      (hi : sites j u ⊆ box n) (i : I) (x : X) (b : ℕ), b ≤ k →
      coeff b (recorded d (scaled z mark) u t j i x) =
      coeff b (Insert.pair (Advance.panel_read hκ p.lower p.F t x (p.R t) hn)
        (product j u mark ∘ Meet.Reading.project hi)
        (Posterior.crop hj (Cell.value hκ p.lower (d.columnAt (B i)) t x (p.R t) (j^2))) *
        normalized p z mark u t x) := measured_scaled d z mark k
  filter_upwards [h₀,h₁,(cell_top hw).eventually_ge_atTop 4,ht.eventually he]
    with s hs hc hj he' n hN hn u hu x hx y h hh a ha
  have hdim : (4:ℝ) ≤ j s := by exact_mod_cast hj
  have h₂ : n ≤ radius (cellScale j) (2*b) s := by
    refine hn.trans (Nat.ceil_mono (Real.exp_le_exp.mpr ?_))
    rw [cell_log,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hdim (Nat.cast_nonneg (α := ℝ) b),
      Nat.cast_nonneg (α := ℝ) b]
  have h₃ : window (cellScale j) s ^ 2 ≤ (((j s)^2:ℕ):ℝ) := by
    rw [cell_log,Nat.cast_pow]
    exact pow_le_pow_left₀ (by linarith only [hdim]) (sub_le_self _ zero_le_one) 2
  have h₄ := Nat.pow_le_pow_left (Nat.le_succ (j s)) 2
  have hu₀ := (sites_mono (u := u) (Nat.le_succ (j s))).trans hu
  have hd := hs n h₂ (h₂.trans hc) h₄ hN h₃ x hx y
    (product _ u mark ∘ Meet.Reading.project hu) (fun _ => product_bound mark hm _)
  rw [he' u (h₂.trans hc) (h₄.trans hN) hu₀ y x h hh,
      he' u (h₂.trans hc) hN hu y x h hh,product_eq mark hu₀ hu]
  exact (normalized_bound hd hh _ a).trans ((mul_le_mul_of_nonneg_right ha
    (pow_nonneg (Real.exp_pos _).le _)).trans (cell_error hj L P))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
