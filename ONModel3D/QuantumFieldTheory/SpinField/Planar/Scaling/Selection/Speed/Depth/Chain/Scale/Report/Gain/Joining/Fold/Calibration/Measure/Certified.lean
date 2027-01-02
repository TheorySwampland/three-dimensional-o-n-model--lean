module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Report
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the ordinary table itself as denominator and charge inverse powers only on the punctured disk. -/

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
    {A : Type} [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Shield.Final.Fair (degree payment)
open Shield.Final.Direct (Exact Delivered physical_bill)
open Attach (starts)
open Normalize (strip)
variable {D C₀ : ℝ} {G₀ : ℂ → Finset Site → ℂ} {α₀ : ℝ → ℂ}

def unpriced (L : ℂ → Finset Site → ℂ) (t : ℂ) (X : Finset Site) :=
  L t X / t^X.card

theorem unpriced_restores (L : ℂ → Finset Site → ℂ) (M : Finset Site) (ht : t ≠ 0) :
    Restores M t L (unpriced L t) := fun X _ =>
  (mul_div_cancel₀ _ (pow_ne_zero X.card ht)).symm

theorem certified (geo : Geometry m H r u δ)
    (hB : 0 ≤ B) (hκ : 0 < κ)
    (hsmall : 2*capacity H*tariff m H C κ*s ≤ 1)
    (hb : 2*capacity H*tariff m H C κ*M.card ≤ B)
    (hd : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone G)
    (hz : Normalize.total Z.zone G 0 ≠ 0)
    (hp : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone L)
    (ho : ∀ X ⊆ Z.zone, ∀ i < X.card, coeff (fun t => L t X) i = 0)
    (hprep : ∀ t ∈ ball (0:ℂ) s, t ≠ 0 → ∀ g, Restores Z.zone t G g →
      Prepared m H U N Z t g C D κ c)
    (hfinal : ∀ t ∈ ball (0:ℂ) s, t ≠ 0 →
      ∀ W ∈ starts (grid Z.zone geo.positive.le) (seedRegister m M) Z.zone,
      ∃ J, Exact m H U t N (M ∪ W) (inserted (unpriced L t) W) J ∧
        ∀ V, Delivered m H U N (M ∪ W) V →
          ‖J V‖ ≤ (B/4*κ^W.card) * (‖t‖^degree V * payment C D V)) :
    Proxy.Ratio m H U N Z M G L s B c := by
  refine ⟨hd,hp,hz,ho,?_⟩
  intro t ht ht₀
  have hg := unpriced_restores G Z.zone ht₀
  have h := hprep t ht ht₀ _ hg
  have hv := physical_bill geo h hB (le_rfl : exp (c*N) ≤ _) ht₀ (hfinal t ht ht₀)
  refine ⟨_,unpriced L t,feeAt C D,κ,tariff m H C κ*‖t‖,exp (c*N),
    hg,unpriced_restores L Z.zone ht₀,hv,le_rfl,?_,?_⟩
  · have ht' : ‖t‖ ≤ s := (show ‖t‖ < s by simpa using ht).le
    have hc : 0 ≤ tariff m H C κ :=
      (mul_nonneg (Real.exp_pos _).le hκ.le).trans (le_max_right ..)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht' (by positivity)).trans hsmall
  exact le_trans (le_of_eq (by ring :
    2*capacity H*(tariff m H C κ*‖t‖)*M.card = 2*capacity H*tariff m H C κ*M.card*‖t‖))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
