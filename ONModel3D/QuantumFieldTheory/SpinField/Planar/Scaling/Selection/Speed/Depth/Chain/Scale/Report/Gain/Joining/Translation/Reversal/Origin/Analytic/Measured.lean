module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Measure
import Mathlib.Tactic.Positivity

/-! Combine the common measured word, insertion and reflected-template budgets on the original stationary jet and each actual enclosure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open Joint.Density (sheet scalar sheet_analytic sheet_base)
open scoped Classical Topology

variable {κ P : Type} [MeasurableSpace P]
    {F G : Frame κ} {o : F.Tables} {d : ℕ}
    (t : Grade.Gain F o) (η : Wide) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    {γ v : ℝ → Fin d → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hv : AnalyticAt ℝ v 0)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 3300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

local notation "R₀" => Start.Contact.raw F o η ((t.down ∘ x) ∘ γ)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {T : Tuning κ} {W : Flow.Family → ℝ}
    (hf : Fit F) (S : F.Solvable ι T d o W)

local notation "P₀" => (fun (w : Flow.Family) (q : Flow.Sphere) (i : Fin d) (z : ℝ) =>
  S.density.form (R₀ z) (w,q,i))


open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Letter.Period
variable {n M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hn : n ≤ M) {φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet n}
    (hφ : Probe.Sampled γ φ)
    {z : Fin d → Jet ℂ n} (hz : ∀ i, Probe.jet n (fun τ => v τ i) = z i)
local notation "π₀" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Q₀" => Joint.Density.atPlace η (t.down ∘ x) D M (π₀) z S.density
local notation "X₀" => Joint.Density.word D M (π₀) o η (t.down ∘ x)
local notation "I₀" => place t η (x := x) S γ v

open Network.Flow.Room (Proper Avoids Enclosure)
open Network.Flow.Mark (Book)
open Network.Flow.Joint.Density (Actual)
open QFTInfra.Foundation (Point)
variable {b : Book κ} {Λ : Mark.Space (Jet ℂ n) →ₗ[Jet ℂ n] Jet ℂ n}
    {P₁ : Module.End (Jet ℂ n) (κ → Jet ℂ n)}
    {χ : ℝ → Jet ℂ n} {k B C H A₀ R : ℝ}

open Translation.Interior.Exterior (paddedPrice margin silent)
open Scaling.Selection.Letter.Period.Magnetic.Insertion
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine (Covariant)
variable (responseMatrix : Matrix κ κ (Jet ℂ n))
    (K : Point 2 → Mark.Space (Jet ℂ n) →ₗ[(Jet ℂ n)] (Jet ℂ n))

local notation "cst" => growth k C H ^ n * coefficientCost F G T η R B C A₀
local notation "J₁" => Chain.field b Λ P₁ responseMatrix K F

include hx hb hγ h₀ hv hφ hz hr

theorem measured_bound
    (A : Actual S η (t.down ∘ x) D M (π₀) z b Λ P₁ χ (Chain.field b Λ P₁ responseMatrix K F))
    (hP : InsertionBound F G η t.a k B (I₀))
    (hη : η.val ≤ 1/2)
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hW : ∀ (w : Flow.Family) (i : ℕ), Transfer.amount t.a w *
      |Arc.coeff 0 (fun y => R₀ y w) i| ≤ C^(1+i) * load G.ratio.val G.cost η.val w)
    (hA : 0 ≤ A₀) (hH : 0 ≤ H)
    (hfront : TemplateBound F K P₁ R (H^n * A₀)) (hK : Covariant K)
    {w : Flow.Family} {q : Flow.Sphere} {y : Point 2} (hw : Enclosure F w q)
    (hq : q.1 = 0) (hy : margin F T R * q.2.val ≤ QFTInfra.Foundation.radius y) :
    Transfer.amount t.a w * |top n (J₁ w y)| ≤ (cst) *
      (paddedPrice G η w q * q.2.val^3 * (QFTInfra.Foundation.radius y)⁻¹^6) := by
  refine shell_order b K P₁ Λ responseMatrix (top n) (remainder n)
    (channels t η hx hγ h₀ hn hφ) hr A.fit t.one hη hC ?_
    hA hH (dilated_front b K P₁ A.ends (mul_nonneg (pow_nonneg hH _) hA) hfront hK)
    A.printed A.ends A.placement hk hB
    (sphere_bound η S A (top n) (source_order t η hx hb hγ h₀ hv S hn hφ hz hP))
    (silent t A) hw hq hy
  intro j w
  have hd : 0 < load G.ratio.val G.cost η.val w := mul_pos (G.diagram.pos w) (Real.exp_pos _)
  exact (hW w j.val).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hC (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) 1)) hd.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
