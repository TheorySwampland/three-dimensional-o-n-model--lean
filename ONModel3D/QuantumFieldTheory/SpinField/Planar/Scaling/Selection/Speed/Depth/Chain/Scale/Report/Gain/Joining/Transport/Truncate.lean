module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate

/-! The discarded part is estimated entirely in the incoming law. Only the bounded mean crosses laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

def truncation (D d Y δ : ℝ) (n : ℕ) :=
  D*(1-exp (-d))⁻¹*exp (-(d*n)) + 2*(D^2/Y) + Y*δ

theorem truncation_bound (hk : 2 ≤ k) (hd : 0 < d) (hY : 0 < Y) (hδ : 0 ≤ δ)
    (h : Near (table p hp (box n)) (table q hq (box n)) δ)
    (hv : Slim hp (2*k) d D V) (hzero : (Hilbert.sample p hp).law V = 0) :
    NormLE p k (truncation D d Y δ n)
      (V - (Hilbert.tests p).expand (box n) (column q hp n Y V)) := by
  have hk' : 0 < k := by omega
  have hlo : NormLE p (2*k) D ((Hilbert.tests p).expand (box n) (reading hp n V)) := by
    rw [expand_reading]
    exact lp_localize hp (by omega) _ hv.whole
  have hc : NormLE p k (2*(D^2/Y))
      (lo hp n V - (Hilbert.tests p).expand (box n) (column p hp n Y V)) := by
    rw [← expand_reading,(Hilbert.tests p).expand_sub]
    refine ⟨Carrier.Transport.expand_memLp ..,?_⟩
    have hmu := (reading_mean hp n V).trans hzero
    have hb := Spin.rest_moment hY hmu hk' 1
    rw [pow_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg hlo.2 2) hY.le) zero_le_two)
  have ht : NormLE p k (D*(1-exp (-d))⁻¹*exp (-(d*n))) (V-lo hp n V) :=
    (slim_lower hv (by omega) (by omega : k ≤ 2*k)).tail hk hd n
  have hu : NormLE p k (Y*δ)
      ((Hilbert.tests p).expand (box n) (column p hp n Y V) -
        (Hilbert.tests p).expand (box n) (column q hp n Y V)) := by
    rw [(Hilbert.tests p).expand_sub]
    exact (column_shift h hY.le hδ V k).expand hk'
  exact (ht.chain hc hk').chain hu hk'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
