module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Nonzero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Execute
import Mathlib.Tactic.Positivity

/-! Keep the uncharged normalization and the marked experiment together on the entire price disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

structure Measurement (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ)
    (Z : Tilt A) (M : Finset Site) (F : Test A)
    (L : ℂ → Finset Site → ℂ) (s B c : ℝ) : Prop where
  test : Reads Z.zone F
  order : ∀ X ⊆ Z.zone, ∀ i < X.card, coeff (fun t => L t X) i = 0
  physical : ∃ (α : ℝ → ℂ) (G G₀ : ℂ → Finset Site → ℂ),
    Normalize.Represents Z.zone s α Z.partition G ∧
    Normalize.Represents Z.zone s α (fun _ => 1) G₀ ∧
    Normalize.Represents Z.zone s α (Normalize.numerator Z F) L ∧
    ∀ t ∈ ball (0:ℂ) s, t ≠ 0 → ∃ (g f : Finset Site → ℂ) (w : ℕ → Finset Site → ℂ) (κ v y : ℝ),
      Restores Z.zone t G g ∧ Restores Z.zone t L f ∧
      Bill m H U N Z M t g f w κ v B y ∧ exp (c*N) ≤ y ∧
      2*capacity H*v ≤ 1 ∧ 2*capacity H*v*M.card ≤ B*‖t‖

variable [MeasurableSingletonClass A]

theorem Measurement.read (h : Measurement m H U N Z M F L s B c)
    (geo : Geometry m H r u δ) (hs : 0 < s) (hc : 0 ≤ c) (ht : t ∈ ball (0:ℂ) s) (ht₀ : t ≠ 0) :
    Z.partition t ≠ 0 ∧
    ∃ (g f : Finset Site → ℂ) (w : ℕ → Finset Site → ℂ) (κ v y : ℝ),
      Restores Z.zone t L f ∧ Z.mean ∅ F t = evaluate t f Z.zone / evaluate t g Z.zone ∧
      Bill m H U N Z M t g f w κ v B y ∧ exp (c*N) ≤ y ∧
      2*capacity H*v ≤ 1 ∧ 2*capacity H*v*M.card ≤ B*‖t‖ := by
  obtain ⟨α,G,G₀,hd,h₀,hp,hx⟩ := h.physical
  obtain ⟨g,f,w,κ,v,y,hg,hf,hb,hy,hv,he⟩ := hx t ht ht₀
  have hy' := (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg N))).trans hy
  have hn := hd.nonzero h₀ hs ht (hg.sum.trans_ne (hb.nonzero geo hy'))
  refine ⟨hn,g,f,w,κ,v,y,hf,?_,hb,hy,hv,he⟩
  rw [Attach.observe_eq _ _ h.test]
  exact hd.direct hp hs ht hn hg hf hb geo hy'

theorem Measurement.away (h : Measurement m H U N Z M F L s B c)
    (geo : Geometry m H r u δ) (hs : 0 < s) (hc : 0 ≤ c) (hc' : c ≤ Real.log 2/4) (hb : 0 ≤ B)
    (ht : t ∈ ball (0:ℂ) s) (ht₀ : t ≠ 0) :
    ‖Z.mean ∅ F t‖ ≤ B * exp (B*‖t‖) := by
  obtain ⟨_,g,f,w,κ,v,y,_,he,hb',hy,hv,he'⟩ := h.read geo hs hc ht ht₀
  have hw := Attach.sumRate_le hb'.positive (capacity H) (N+1)
  have ha := (hb'.layers geo hc hb le_rfl hy).start
    hc' hb'.positive hv (Packet.seed_count m (N+1) M)
  rw [he]
  exact (ha.bound (Real.one_le_exp (by positivity)) hb).1.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)).trans he')) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
