module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Origin

/-! The original and marked finite tables give an analytic quotient on the common disk. Its denominator is checked by the ordinary terminal payment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Normalize (total total_regular)

def value (Z : Tilt A) (G L : ℂ → Finset Site → ℂ) (z : ℂ) :=
  total Z.zone L z / total Z.zone G z

structure Ratio (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A)
    (M : Finset Site) (G L : ℂ → Finset Site → ℂ) (s B c : ℝ) : Prop where
  ordinary : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone G
  marked : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone L
  initial : total Z.zone G 0 ≠ 0
  order : ∀ X ⊆ Z.zone, ∀ i < X.card, coeff (fun t => L t X) i = 0
  paid : ∀ t ∈ ball (0:ℂ) s, t ≠ 0 →
    ∃ (g f : Finset Site → ℂ) (w : ℕ → Finset Site → ℂ) (κ v y : ℝ),
      Restores Z.zone t G g ∧ Restores Z.zone t L f ∧
      Bill m H U N Z M t g f w κ v B y ∧ exp (c*N) ≤ y ∧
      2*capacity H*v ≤ 1 ∧ 2*capacity H*v*M.card ≤ B*‖t‖

variable (h : Ratio m H U N Z M G L s B c)

include h

theorem Ratio.nonzero (geo : Geometry m H r u δ) (hc : 0 ≤ c)
    (ht : t ∈ ball (0:ℂ) s) : total Z.zone G t ≠ 0 := by
  by_cases hn : t = 0
  · exact hn.symm ▸ h.initial
  obtain ⟨_,_,_,_,_,_,hg,_,hb,hy,_⟩ := h.paid t ht hn
  exact hg.sum.trans_ne (hb.nonzero geo ((Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _))).trans hy))

theorem Ratio.regular (geo : Geometry m H r u δ) (hc : 0 ≤ c) :
    DifferentiableOn ℂ (value Z G L) (ball 0 s) :=
  fun t ht => ((total_regular (h.marked t ht)).div (total_regular (h.ordinary t ht))
    (h.nonzero geo hc ht)).differentiableAt.differentiableWithinAt

theorem Ratio.bound (geo : Geometry m H r u δ) (hs : 0 < s)
    (hc : 0 ≤ c) (hc' : c ≤ Real.log 2/4) (hb : 0 ≤ B) (ht : t ∈ ball (0:ℂ) s) :
    ‖value Z G L t‖ ≤ B * exp (B*‖t‖) := by
  have ha (z : ℂ) (hz : z ∈ ball (0:ℂ) s) (hn : z ≠ 0) :
      ‖value Z G L z‖ ≤ B * exp (B*‖z‖) := by
    obtain ⟨_,_,_,_,_,_,hg,hf,hb',hy,hv,he⟩ := h.paid z hz hn
    have hw := Attach.sumRate_le hb'.positive (capacity H) (N+1)
    have hp := (hb'.layers geo hc hb le_rfl hy).start
      hc' hb'.positive hv (Packet.seed_count m (N+1) M)
    rw [value,hf.sum,hg.sum]
    exact (hp.bound (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _))) hb).1.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)).trans he)) hb)
  by_cases hn : t = 0
  · subst t
    have hi := (h.regular geo hc).continuousOn.continuousAt (isOpen_ball.mem_nhds ht)
    simpa using at_origin hs hi.norm ha
  exact ha t ht hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy
end
