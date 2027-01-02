module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Tail
import Mathlib.Tactic.Linarith

/-! Compare the normalized measurements for any two nested cutoffs inside the original support. The two measurements use the same detector, the same reference and the same physical layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Lag Lag.Panel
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


set_option maxHeartbeats 2300000 in
theorem nested (d : Directions p B) (z : ℝ) {mark : Fin 2 → A → ℝ}
    (hm : ∀ i x, |mark i x| ≤ 1)
    {J : ℕ → ℝ} (hw : Horizon.Wide g l w J (cellScale j) p.R S)
    (k b L P : ℕ) :
    ∀ᶠ s in l, ∀ u : List Signal.Mark,
      let n := radius (cellScale j) b s
      (2*j s)^2 ≤ n → sites (2*j s) u ⊆ box n →
      ∀ d₁ d₂ : ℕ, j s/2 ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ 2*j s →
      ∀ x, ‖x‖ ≤ 1 → ∀ y : I, ∀ h ≤ k, ∀ a : ℝ,
      |a| * testNorm k 1 (normalized p z mark u ((t₀) s) x) ≤ exp ((L:ℝ)*j s) →
        |a * (coeff h (recorded d (scaled z mark) u ((t₀) s) d₁ y x) -
          coeff h (recorded d (scaled z mark) u ((t₀) s) d₂ y x))| ≤ exp (-(P:ℝ)*j s) := by
  obtain ⟨ht,hr⟩ := cell_position hw
  have hj := cell_top hw
  have hact := cell_positive (narrow_top hj)
  have hr' := (narrow_window hj).trans_isLittleO hr
  have h₀ := cutoff d ht hact hr' k (4*b) (2*(3*P+3*L))
  have h₁ := p.supply ht hact hr' (4*b)
  filter_upwards [h₀,h₁,hj.eventually_ge_atTop 8,ht.eventually (measured_scaled d z mark k)]
    with s hs hc hj he u
  intro n hN hu d₁ d₂ hlow hle htop x hx y h hh a ha
  have hd := narrow_radius hj b
  have h₂ := hd.trans hc
  have h₃ : window (cellScale (narrow j)) s ^ 2 ≤ ((d₁^2:ℕ):ℝ) := by
    rw [cell_log,Nat.cast_pow]
    have hdim : (1:ℝ) ≤ narrow j s := Nat.one_le_cast.mpr (by unfold narrow; omega)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hdim) ((sub_le_self _ zero_le_one).trans
      (Nat.cast_le.mpr hlow)) 2
  have h₄ := Nat.pow_le_pow_left hle 2
  have h₅ := (Nat.pow_le_pow_left htop 2).trans hN
  have hu₁ := (sites_mono (u := u) htop).trans hu
  have hu₀ := (sites_mono (u := u) hle).trans hu₁
  have ht := hs n hd h₂ h₄ h₅ h₃ x hx y
    (product _ u mark ∘ Meet.Reading.project hu₁) (fun _ => product_bound mark hm _)
  rw [he u h₂ (h₄.trans h₅) hu₀ y x h hh,
    he u h₂ h₅ hu₁ y x h hh,product_eq mark hu₀ hu₁]
  exact (normalized_bound ht hh _ a).trans ((mul_le_mul_of_nonneg_right ha
    (pow_nonneg (Real.exp_pos _).le _)).trans (narrow_error hj L P))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
