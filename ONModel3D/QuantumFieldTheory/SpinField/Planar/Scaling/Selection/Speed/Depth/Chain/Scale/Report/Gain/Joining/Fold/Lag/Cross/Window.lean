module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Narrow
import Mathlib.Tactic.Positivity

/-! Uniformize over every diverging depth below the given inner window, with unchanged center, detector, direction and chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Resolvent (Sequence)
open Actual Potential
open Actual.Ancestor
open Actual.Ancestor.Insert (pair before after)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {U : ℤ → Reference.Expansion ℕ A X} {s j n k t : ℕ} {x y : X}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

local notation "H" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "U₀" => fun t => Panel.localWords (Meet.Reading.Sample.law ((Q₀) t)) (H t)
local notation "θ" => fun (s j : ℕ) => Actual.Window.direction R (fun _ => -(j:ℤ)) s
local notation "t₀" => fun (s j : ℕ) => move (-(j:ℤ)) s

open Meet
open Meet.Weight (actual)
open Chain.Scale.Report (layers)
open Selection.Path
open Actual.Ancestor.Coordinate.Center (Native)

variable {Z₀ : ∀ s i, Lower (layers Z s i) κ}
    (hx : Label.Exact g (actual w J) (Row.base (Test.samples hκ Z₀)
      (Row.rows w J (measured_rows (Jet.row p.R p.F))) (D.pull v.K)) R)
    (hr : Compare.Response g (actual w J) (Row.base (Test.samples hκ Z₀)
      (Row.rows w J (measured_rows (Jet.row p.R p.F))) (D.pull v.K))
      (Test.tests A).mass ((Test.tests A).cylinders.operator D) R)

local notation "E₀" => Row.base (Test.samples hκ Z₀) (Row.rows w J H) (D.pull v.K)
local notation "W₀" => Meet.Detection.Cylinders.words (Meet.Reading.Tests.cylinders (Test.tests A)) E₀ R

include hx hr in
theorem compared (hp : p.Certified)
    (hnative : ∀ n, Native g hκ p.lower (fun s => p.R s+1) p.Y p.F n)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hS : J ≤ fun s => (Actual.Integrability.cap S s:ℝ))
    (hR : J ≤ fun s => (Actual.Integrability.cap (Horizon.reserve p.R) s:ℝ))
    {T : ℕ → ℕ} (hN : ∀ᶠ s in g, T s ≤ actual w J s) (k b P : ℕ) :
    ∀ᶠ z : ℕ × ℕ in TreeJet.late g T,
      Compared v.interior W₀ (fun s j => Lag.charge d R s j) k b z.1 z.2 (exp (-(P:ℝ)*z.2)) := by
  let Goal := fun s j => Compared v.interior W₀ (fun s j => Lag.charge d R s j)
    k b s j (exp (-(P:ℝ)*j))
  refine (TreeJet.later_iff (l := g) (T := T) (f := Goal)).mpr ?_
  refine Magnetic.Word.Trace.uniform (P := Goal) ?_
  intro l hl u hu hT
  have h₀ : ∀ᶠ s in l, u s ≤ actual w J s :=
    (hT.and (hN.filter_mono hl)).mono fun _ h => h.1.trans h.2
  have hwide := cell_wide hw hJ hS hR hl hu h₀
  have ht := (cell_position hwide).1
  have ht' := (Contact.shifted hw hJ le_rfl).comp ht
  have hcurrent : Tendsto (fun s => (s,u s)) l (TreeJet.late g T) :=
    tendsto_inf.mpr ⟨(tendsto_id.mono_right hl).prodMk hu,tendsto_principal.mpr hT⟩
  filter_upwards [h₀,hu.eventually_ge_atTop k,hu.eventually_ge_atTop 4,
    hcurrent.eventually (Panel.late_price (R := R) B.toBasis hr.growth k one_pos),
    (Panel.active hx hr).filter_mono hl,ht.eventually (visible p k),ht'.eventually (visible p k),
    (Ancestor.Coordinate.Forward.transition hx hr).filter_mono hl,
    update d hp hnative hwide k b (2*(P+3))] with s hu₀ hk hj hpay ha hv hv' he hlocal
  have htime := hlocal.1
  have ha' := ha (u s-1) (by omega) (by omega)
  rw [htime] at ha'
  have he' := he (-(u s:ℤ)) (by omega) (by omega)
  rw [Row.rows,Row.index,ite_eq_left (by omega : (-(u s:ℤ)).natAbs ≤ actual w J s),
    show -(u s:ℤ)+1 = -((u s-1:ℕ):ℤ) by omega] at he'
  have hprice : ∀ i ≤ k, Panel.pullPrice B.toBasis ((θ) s (u s)) i ≤ exp (u s) :=
    fun i hi => (hpay i hi).trans_eq (by simp)
  have hh := transferred (e := 2*cellScale u s^(2*(P+3))) (b := b) d hr.zero rfl htime (ha (u s) hu₀ (by omega)) ha' hv hv' he'
    hprice (by unfold cellScale; positivity) hlocal.2
  intro n hn h₁ h₂ a hA x hx y hy
  exact (hh n hn h₁ h₂ a hA x hx y hy).trans (expense hj hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
