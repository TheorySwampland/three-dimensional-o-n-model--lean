module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Scale
import Mathlib.Tactic.Ring

/-! Normalize the measured insertion on its physical sphere. The bound on its top coefficient retains the fixed growth rate from the full density table. -/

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

set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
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
variable {K B : ℝ}

include hx hb hγ h₀ hv hφ hz in
theorem source_order (hP : InsertionBound F G η t.a K B (I₀))
    (w : Flow.Family) (q : Flow.Sphere) (hw : Proper F w) :
    Transfer.amount t.a w * |top n (Q₀ (w,q))| ≤ K^n * B * weightAt G η w q := by
  have ht : 0 < Transfer.amount t.a w := pow_pos (one_pos.trans_le t.one) _
  have hh := (hP w q hw.legal).bound n
  rw [← mul_div_assoc,le_div_iff₀ ht,mul_comm _ (Transfer.amount t.a w)] at hh
  rw [← place_match t η hx hb hγ h₀ hv S hn hφ hz,Probe.jet_top]
  exact hh.trans_eq (by ring)

theorem sphere_bound {J : Type} [CommRing J] [Algebra ℝ J]
    {π : Joint.Density.Reading (Separated.Quotient D M) J} {z' : Fin d → J}
    {b : Book κ} {L : Mark.Space J →ₗ[J] J} {P : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Flow.Family → Point 2 → J}
    {ξ : (Fin d → ℝ) → Table.Map F.Tone} {c K₀ : ℝ}
    (A : Actual S η ξ D M π z' b L P χ I) (μ : Module.Dual ℝ J)
    (h₁ : ∀ w q, Proper F w → Transfer.amount c w *
      |μ (Joint.Density.atPlace η ξ D M π z' S.density (w,q))| ≤ K₀ * weightAt G η w q)
    (w : Flow.Family) (y : Point 2) (hw : Proper F w) (hy : Avoids F T w y) :
    Transfer.amount c w * |μ (I w y)| ≤ ((F.around T.fine w y).2.val^3)⁻¹ *
      (K₀ * weightAt G η w (F.around T.fine w y)) := by
  let q := F.around T.fine w y
  have he : (q.2.val^3)⁻¹ • Joint.Density.atPlace η ξ D M π z' S.density (w,q) = I w y :=
    Start.Physical.normalized A (A.ample.around A.fit A.placement hw hy)
  have hp := inv_pos.mpr (pow_pos q.2.property 3)
  rw [← he,map_smul,smul_eq_mul,abs_mul,abs_of_pos hp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h₁ w q hw) hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
