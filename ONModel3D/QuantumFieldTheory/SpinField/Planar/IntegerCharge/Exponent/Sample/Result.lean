module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Packet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Shape
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Upper
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Lower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Separation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Transfer

/-! One comparison works for both arbitrary independent windows and
the fixed-width experiment determining each logarithmic increment.
Only the lower bound uses the two inner records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical NonGaussian Scaling Scaling.Collision Split Filter
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ H : ℝ} {ρ : Fusion.Slope}

theorem price_pos (hν : IsFreeBoundaryState betaChi ν) (i k j : ℕ) :
    0 < Price ν i k j :=
  mul_pos (div_pos (rate_pos hν _) (rate_pos hν _)) (div_pos (rate_pos hν _) (rate_pos hν _))

theorem cost_eq (hν : IsFreeBoundaryState betaChi ν) (i k j : ℕ) :
    Box.cost ν i k j = (mass ν j)^2 * Price ν i k j := by
  rw [Box.cost, Box.single, ← rate_mul hν j, Price]
  ring

private theorem normal (hν : IsFreeBoundaryState betaChi ν) (i k j : ℕ) (q D : ℝ) :
    q^4 * (D * Box.cost ν i k j) = D * (q^2 * mass ν j)^2 * Price ν i k j := by
  rw [cost_eq hν]
  ring

theorem value_limit (h : Magnetic ν S z μ Δ) (X Y : QFTInfra.Foundation.Point 2)
    (f g : Fin 2 → RealTest) (u v : Spacing) :
    Tendsto (fun j => Value (law ν S z (step j)) X Y f g u v) atTop
      (𝓝 (Value μ X Y f g u v)) := by
  have ht : Tendsto step atTop atBot :=
    Fusion.step_tendsto.comp (tendsto_add_atTop_nat 1)
  simp only [Value, fourPoint_eq]
  exact (Complex.continuous_re.tendsto _).comp ((tendsto_moment h.limit _ _).comp ht)

set_option maxHeartbeats 500000 in
theorem estimates (h : Magnetic ν S z μ Δ) (ρ : Fusion.Slope) (hH : 1 ≤ H) :
    Estimates ν μ ρ H := by
  intro X Y hxy f g hf hg
  obtain ⟨D,b,hD,hb,hb',hF,hG⟩ := shapes hf hg
  obtain ⟨c,C,hc,hC,hp⟩ := packet hD hb hb'
  obtain ⟨L,hL,hlo⟩ := lower h hc
  obtain ⟨T,hT,hhi⟩ := upper h b hC
  obtain ⟨B,N,hB,hbox⟩ := Box.lower h ρ H hH
  obtain ⟨l,W,hl,hW,hd⟩ := density h
  refine ⟨D,L*B*l^2,T*W^2,b+10,hD,by positivity,by positivity,?_⟩
  intro m n hm hn u v hu hv
  refine ⟨_,value_limit h X Y f g u v,?_⟩
  filter_upwards [hd, eventually_ge_atTop (N+m+n)] with j hj hN
  have hi : j-m+b+10 ≤ j := by omega
  have hk : j-n+b+10 ≤ j := by omega
  obtain ⟨o,ho,hP⟩ := hp (Nat.sub_add_cancel (by omega : m ≤ j)) hm hu hF X
  obtain ⟨r,hr,hQ⟩ := hp (Nat.sub_add_cancel (by omega : n ≤ j)) hn hv hG Y
  obtain ⟨hs,hcross⟩ := separation hxy ho hr hi hk
  have hq := price_pos h.free (j-m) (j-n) j
  have hz : 0 < (z (step j)).val := (z _).property
  rw [Value, moment_read ν h.raw z j _ _ _ _ hP.support hQ.support]
  constructor
  · refine (mul_le_mul_of_nonneg_left (hhi hi hk hP hQ hcross)
      (pow_nonneg hz.le 4)).trans ?_
    rw [normal h.free]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hl.le.trans hj.1) hj.2 2) hT.le) hq.le
  intro hr₁ hr₂
  have hb₀ := hbox (j-m) (j-n) j (by omega) (by omega) (by omega) (by omega) hr₁ hr₂ _ hs
  have hv₀ := Box.vol_pos (j-m)
  have hv₁ := Box.vol_pos (j-n)
  have he := (mul_le_mul_of_nonneg_left hb₀
    (show 0 ≤ L / ((Box.vol (j-m))^2 * (Box.vol (j-n))^2) by positivity)).trans
    (hlo hP hQ hcross)
  have hc₀ : L * B * Box.cost ν (j-m) (j-n) j ≤
      reading ν (patch (j-m) b o) (patch (j-n) b r)
        (weights j (localize f X u)) (weights j (localize g Y v)) :=
    le_trans (le_of_eq (by field_simp)) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc₀ (pow_nonneg hz.le 4))
  rw [normal h.free]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl.le hj.1 2) (mul_pos hL hB).le) hq.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
