module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Endpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Restore the dual action of the posterior on the whole panel.
The polynomial degree remains independent of the spatial cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Reverse (normAt normAt_mono normAt_lift lift)
open Actual.Update (Layers posterior vary)
open Actual.Update.Ring (input moment_iff input_le energy_price marginal read_fibre rough)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N k d n t l j s : ℕ} {δ D M a B : ℝ} {H : Layers A}
    {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)


open Update.Dual (reading reading_apply)
open Update.Ring (span span_pos Step Physical)
open Reverse (mass mass_nonneg)
open Real (exp)
open MeasureTheory

variable {F : Reverse.Row A s} {c : ℝ} {R : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

def transfer (m n d t R : ℕ) (c : ℝ) :=
  (tariff m n + 2*(2^d*mass d c))*overhead (d+3*n) t c *
    (1+(R:ℝ)+(span n:ℝ))^(d+3*n)

theorem transfer_nonneg (m n d t R : ℕ) (c : ℝ) : 0 ≤ transfer m n d t R c := by
  have := tariff_nonneg m n
  have := mass_nonneg d c
  have := overhead_pos (d+3*n) t c
  unfold transfer
  positivity

include hz in
set_option maxHeartbeats 700000 in
theorem reading_unit (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 2 ≤ k) (hδ : 0 < δ) (hH : Decays q (field_order n k t l) δ 1 H)
    (hF : Fine z k d (t+1) l D F) (hD : 0 ≤ D) (hc' : 0 < c)
    (hr : ∀ N ≥ R, ∀ (hs : N ≤ s) (j : ℕ), span n*j ≤ N → ∀ (hn : j ≤ N) (f : Word A j → ℝ),
      |reading hc hq n H F (lift (hn.trans hs) f) -
        F (lift hs (posterior hc hq N n H (lift hn f)))| ≤
        D*(2^d*mass d c*exp (-(c*N)))*normAt q (input n k) f) :
    Fine q (input n k) (d+3*n) t (l+n+2) (D*transfer m n d t R c) (reading hc hq n H F) := by
  intro j hj f a ha B hB hf hl
  let V (i : ℕ) := if h : j ≤ i ∧ i ≤ s then
    F (lift h.2 (posterior hc hq i n H (lift h.1 f))) else 0
  have hv (i : ℕ) (h : j ≤ i) (hs : i ≤ s) :
      V i = F (lift hs (posterior hc hq i n H (lift h f))) := dite_eq_left ⟨h,hs⟩
  have he : V s = reading hc hq n H F (lift hj f) := by
    rw [hv _ hj le_rfl,Reverse.lift_self,reading_apply]
  let r := min s (R+span n*j)
  have hrj : j ≤ r := le_min hj ((Nat.le_mul_of_pos_left _ (span_pos n)).trans
    (Nat.le_add_left _ _))
  have hn := tariff_nonneg m n
  have hm := mass_nonneg d c
  have he' : |V s| ≤ (D*tariff m n+2*(D*(2^d*mass d c)))*overhead (d+3*n) t c*
      (1+(r:ℝ))^(d+3*n)*(a^t*B) := by
    refine endpoint hc' ha.1 ha.2 hB (by positivity) (by positivity) (min_le_left _ _) ?_ ?_
    · intro i hi hs
      rw [hv _ (hrj.trans hi) hs]
      exact local_bound hc hq hz hh ht hk ha.1 ha.2 hδ hH hF hD (hrj.trans hi) hs f hB hf hl
    intro i hi hs
    rw [he,hv _ (hrj.trans hi) hs.le]
    unfold r at hi
    refine (hr i (by omega) hs.le j (by omega) (hrj.trans hi) f).trans ?_
    rw [← mul_assoc D]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  rw [he] at he'
  have hbound : 1+(r:ℝ) ≤ (1+(R:ℝ)+(span n:ℝ))*(1+(j:ℝ)) := by
    have hu : (r:ℝ) ≤ (R:ℝ)+(span n:ℝ)*j := by exact_mod_cast min_le_right s (R+span n*j)
    linarith only [hu,Nat.cast_nonneg (α := ℝ) (span n),Nat.cast_nonneg (α := ℝ) j,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) j)]
  have ho := overhead_pos (d+3*n) t c
  refine he'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hbound (d+3*n)) (by positivity))
    (mul_nonneg (pow_nonneg ha.1.le _) hB)).trans_eq ?_)
  unfold transfer
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
