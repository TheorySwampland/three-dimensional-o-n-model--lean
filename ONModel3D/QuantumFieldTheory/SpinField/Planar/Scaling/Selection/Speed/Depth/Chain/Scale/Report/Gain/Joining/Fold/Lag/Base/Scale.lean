module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Sample
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bound all measured coefficients at arbitrary active radii by a fixed power of any exponential price dominating the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ}
    {L : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {S : Finset Site} {x y : X} {a : Fin 2 → A → ℝ} {u : List Signal.Mark}
open Critical Network
open Network.Flow.Mark (Book)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {κ : Type} [Fintype κ]
    {F : Flow.Frame κ} {b : Book κ} {q : ℕ × ℕ → Letters A}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → (↥(box (j^2)) → A) → Direction}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem Sample.quote (h : Sample l T L a U q V k) (F : Flow.Frame κ)
    (hK : 1 ≤ K) (hε : 0 < ε) :
    ∀ᶠ z : ℕ × ℕ in late l T, ∀ x, ‖x‖ ≤ 1 →
      ∀ i, Band.Live F K z.2 i → (Axis.scale F i z.2).val ≤ exp (ε*z.2) →
      let G := exp (2*ε*z.2)
      2 ≤ G ∧ Profile.rootCost k ≤ G ∧ weight F ≤ G ∧ (∀ b v, |a b v| ≤ G) ∧
      Panel.RealLeg (q z) a (Panel.distance F i z.2) G ∧
      (table (h.baseline z.1 (-(z.2:ℤ))) (pairSites (Panel.distance F i z.2)) x).price
        (Kernel.reveal id) k 2 ≤ G^2 ∧
      ∀ y, ‖y‖ ≤ 1 → ∀ u,
        testNorm k 1 (insertMarked a U z.1 z.2 (marks F i z.2 u)
          (V z.1 z.2) x y) ≤ G^readPower k (Panel.length F) := by
  obtain ⟨B,hB,hc⟩ := covering F
  obtain ⟨d₀,Z,hZ,hf⟩ := h.floor
  have h₁ := Base.price h.price B k hB (show 0 < 2*ε by positivity)
  filter_upwards [late_high.eventually hc,late_high.eventually (distance_eventually F hK d₀),
    late_high.eventually (eventually_ge_atTop (Panel.length F)),
    late_high.eventually (eventually_ge_atTop 3),
    late_high.eventually (fare a F k Z hε),hf,h₁,h.charge (2*ε) (by positivity)]
    with z hS hD hl hj ht hv hg hV x hx i hi hq'
  let M := exp (ε*z.2)
  let G := exp (2*ε*z.2)
  have he : G = M*M := by
    unfold G M
    rw [← Real.exp_add]
    congr 1
    ring
  obtain ⟨h₂,hR,hk,hW,ha,hU⟩ := ht
  have hM : M ≤ G := by
    rw [he]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_trans (by norm_num) h₂)
  have hf' : Panel.RealLeg (q z) a (Panel.distance F i z.2) G := by
    refine real_leg hZ (hv _ (hD i hi)) ?_
    rw [he]
    exact mul_le_mul hU hq' (Axis.scale F i z.2).property.le (Real.exp_pos _).le
  have hp := h.baseline z.1 (-(z.2:ℤ))
  have h₀ (S : Finset Site) (v : ↥S → A) : 0 < entries (q z) S v :=
    (hp.1 S v).trans_eq (h.actual z S v)
  have h₃ := h₂.trans hM
  refine ⟨h₃,hR.trans hM,hW.trans hM,(fun i v => (ha i v).trans hM),hf',?_,?_⟩
  · exact hg hp x hx _ (Panel.axis_inside (hS i).1) (pair_card (by omega) _)
  intro y hy u
  exact leg hp (h.actual z) h₃ (hR.trans hM) (fun i v => (ha i v).trans hM)
    h₀ (h.hom z) (hk.trans hM) hj hl (hS i).1 u ((hS i).2 u)
    (hg hp x hx) hf' (hV x hx y hy)

theorem Sample.scale (h : Sample l T L a U q V k) (hE : F.ends = b.ends)
    (hK : 1 ≤ K) (hε : 0 < ε) :
    ∀ᶠ z : ℕ × ℕ in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      ∀ i, Band.Live F K z.2 i → (Axis.scale F i z.2).val ≤ exp (ε*z.2) →
      ∀ c h, h ≤ k →
      |measured F b a U V z.1 x y z.2 i c h| ≤ exp (2*ε*total F k*z.2) := by
  filter_upwards [h.quote F hK hε] with z ht x hx y hy i hi hv c r hr
  obtain ⟨h₂,_,hW,_,_,_,hu⟩ := ht x hx i hi hv
  let G := exp (2*ε*z.2)
  have hM : exp (ε*z.2) ≤ G := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hε]) (Nat.cast_nonneg _))
  refine le_trans (b := G^total F k) ?_ ?_
  · exact current (E := fun s j u => insertMarked a U s j u (V s j))
      h₂ hE (hv.trans hM) hW hr (hu y hy) c
  unfold G
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
