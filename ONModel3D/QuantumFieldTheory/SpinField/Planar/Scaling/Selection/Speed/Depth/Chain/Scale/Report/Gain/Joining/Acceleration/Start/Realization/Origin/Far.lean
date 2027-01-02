module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Around
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! On a distant annulus, change the insertion scale to the true remoteness of the point before using the zero-width price estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt)
open Letter.Period
open Letter.Period.Magnetic.Germ (sample sample_zero)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Selection.Valuation (reduction reduction_surjective constant_reduction)
open Network.Flow.Joint.Density (Actual Reading atPlace)
open scoped Classical Topology

variable {d M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hD : ∀ i, MvPowerSeries.constantCoeff (D i) = 0)
    (φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet 0)
local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm 0))
  (Separated.evaluate (Nat.zero_le M) φ)

open Filter MeasureTheory Finset
open Network.Volume (Space)
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point)
open Transfer.RealArc (column matrix sampled shrink)
open Start.Contact (raw)
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F G : Frame κ} {T : Tuning κ} {η : Wide} {W : Values}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {S : F.Solvable ι T d o W}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
    {ξ : (Fin d → ℝ) → Table.Map F.Tone} {z : Fin d → Jet ℂ 0}
    {b : Book κ} {L : Mark.Space (Jet ℂ 0) →ₗ[Jet ℂ 0] Jet ℂ 0}
    {P : Module.End (Jet ℂ 0) (κ → Jet ℂ 0)}
    {χ : ℝ → Jet ℂ 0} {I : Flow.Family → Point 2 → Jet ℂ 0}
    (A : Actual S η ξ D M (AlgHom.comp (Subalgebra.val (realForm 0))
      (Separated.evaluate (Nat.zero_le M) φ)) z b L P χ I)
    (v : ℝ → Fin d → ℝ) (hv : ∀ i, top 0 (z i) = v 0 i)
    (hp : G.protect = F.protect)
local notation "R₀" => raw F o η x
local notation "C₀" => column e S v
local notation "D₀" => matrix e S
local notation "T₀" => sampled (shrink S) η x
local notation "H₀" => atPlace η ξ D M (π₁) z S.density

variable {K u r b₀ : ℝ} {X : Finset Site} {w : Flow.Family}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u)
    (hb : Transfer.Bulk.Size G u r b₀) (hw : Carrier G u r X w)
set_option maxHeartbeats 1500000

open Network.Flow.Room (Proper Avoids around_power clearance_lt reduction reduction_pos)
variable (t : Grade.Gain F o) (hc : t.a * F.cost ≤ G.cost)
local notation "J" => Transfer.Bulk.display G T b₀ r Set.univ (R₀ 0) (fun _ => R₀ 0)
    (C₀ 0) (D₀ 0) (T₀ 0)

variable {y₀ : Space} {q : Flow.Sphere}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem reciprocal (h₁ : 0 < ‖y₀‖) (h₂ : ‖y₀‖ / 2 ≤ clearance w (WithLp.ofLp y₀))
    (h₃ : w.1 ≠ 0) (F : Frame κ) (T : Tuning κ) :
    ((F.around T.fine w (WithLp.ofLp y₀)).2.val^3)⁻¹ ≤
      (2 * reduction F T)^3 * (‖y₀‖⁻¹)^3 := by
  have h₄ := h₂.trans_lt (clearance_lt F T h₃ (WithLp.ofLp y₀))
  rw [← inv_pow,← mul_pow]
  apply pow_le_pow_left₀ (inv_pos.mpr (Subtype.property _)).le
  rw [← div_eq_mul_inv,le_div_iff₀ h₁,inv_mul_eq_div,
    div_le_iff₀ (F.around T.fine w (WithLp.ofLp y₀)).2.property,mul_assoc]
  exact (div_lt_iff₀' (by norm_num : (0:ℝ) < 2)).mp h₄ |>.le

include A in
theorem vacant (hw' : Proper F w) (hn : w.1 = 0) (y₀ : Space) :
    I w (WithLp.ofLp y₀) = 0 := by
  let q := F.around T.fine w (WithLp.ofLp y₀)
  have hh := A.vacuum hw' hn q (around_power ..)
  rw [Joint.Density.lifted] at hh
  have he := congrArg (fun z => (q.2.val^3)⁻¹ • z) hh
  rw [smul_zero,inv_smul_smul₀ (pow_pos q.2.property 3).ne'] at he
  exact he

include hD e hp A hv hc h hs hb

theorem remote_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : Flow.Family) (a : Wide), Carrier G u r X w →
      ∀ y₀ : Space, 0 < ‖y₀‖ →
      (w.1 ≠ 0 → ‖y₀‖ / 2 ≤ clearance w (WithLp.ofLp y₀)) →
      ‖J w y₀‖ ≤ B * Slot.price G a.val w / Transfer.amount t.a w * (‖y₀‖⁻¹)^3 := by
  obtain ⟨C,hC,hc'⟩ := place_bound hD φ e A v hv t hc
  have ht := reduction_pos F T
  refine ⟨(2 * reduction F T)^3 * C,mul_nonneg (by positivity) hC,fun w a hw' y₀ hy hr => ?_⟩
  have ha : 0 < Transfer.amount t.a w := pow_pos (one_pos.trans_le t.one) _
  have hs' := Slot.price_pos G a.val w
  rw [display hD φ e A v hv hp h hs hb hw']
  split
  · next hz =>
      have hi := Transfer.Bulk.site_input h hs hb hw' hz
      have hw₀ := (Physical.sound A.ample A.fit A.placement e.period e.long hp hi).proper
      by_cases he : w.1 = 0
      · rw [vacant φ A hw₀ he,map_zero,norm_zero]
        positivity
      have hg := h.margins.avoids (s := (WithLp.ofLp y₀,Frame.unit.2)) hz
      rw [Avoids,e.period] at hg
      let q := F.around T.fine w (WithLp.ofLp y₀)
      have hq : (q.2.val^3)⁻¹ • H₀ (w,q) = I w (WithLp.ofLp y₀) :=
        Physical.normalized A (A.ample.around A.fit A.placement hw₀ hg)
      rw [← hq,map_smul,norm_smul_of_nonneg (inv_pos.mpr (pow_pos q.2.property 3)).le]
      exact (mul_le_mul (reciprocal hy (hr he) he F T) (hc' w q a hw₀.legal)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [norm_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
