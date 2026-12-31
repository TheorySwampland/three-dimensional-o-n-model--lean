module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed wall the prediction varies at most linearly with
the displacement, uniformly over all lattice displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

variable {u : Ultrafilter ℕ} {N m : ℕ → ℕ} {X : ℕ → Observable} {k : ℕ} {d : ℝ}

theorem ratio_room (hn : Tendsto N u atTop) (hd : 0 < d) :
    ∀ᶠ i in u, 0 < N i ∧ 0 < ⌊d*N i⌋₊ ∧ (N i:ℝ)/⌊d*N i⌋₊ ≤ 2/d := by
  have hs := (Gap.fraction_grows tendsto_id hd).comp hn
  filter_upwards [hn.eventually_gt_atTop 0,hs.eventually_gt_atTop 0,
    (radius_limit hn hd).eventually_const_lt (half_lt_self hd)] with i hi hi' he
  change 0 < ⌊d*N i⌋₊ at hi'
  refine ⟨hi,hi',?_⟩
  rw [div_le_div_iff₀ (by positivity) hd]
  rw [lt_div_iff₀ (by positivity)] at he
  linarith

theorem multiple_order (hn : Tendsto N u atTop)
    {a : ℝ} (hm : Tendsto (fun i => (m i:ℝ)/N i) u (𝓝 a))
    (c : ℕ) (hd : 0 < d) (hc : c*a < d) :
    ∀ᶠ i in u, c*m i < ⌊d*N i⌋₊ := by
  have ht : Tendsto (fun i => ((c*m i:ℕ):ℝ) / N i) u (𝓝 (c*a)) := by
    simpa only [Nat.cast_mul,mul_div_assoc] using hm.const_mul (c:ℝ)
  exact (time_order hn ht (radius_limit hn hd) hc).1

theorem moves (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (h : PowerPrice u N X k) (d : ℝ) (hd : 0 < d) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n in u, ∀ v ∈ box ⌊(ε:ℝ) * N n⌋₊,
      prediction (shift v (X n) - X n) ⌊d * N n⌋₊ ≤ C*ε := by
  obtain ⟨C,hC,hw⟩ := windows ht hn h
  obtain ⟨G,hG,c,hc,hp⟩ := step_bound ht k hC
  obtain ⟨_,_,hx⟩ := h
  have hc' : 0 < (c:ℝ) := Nat.cast_pos.mpr hc
  refine ⟨G*(2/d)^(k+1),by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hd hc')] with ε hε
  have ha := hε.1
  have hs := multiple_order hn (radius_limit hn ha) c hd ((lt_div_iff₀' hc').mp hε.2)
  filter_upwards [((Gap.fraction_grows tendsto_id hd).comp hn).eventually hp,
    ((Gap.fraction_grows tendsto_id ha).comp hn).eventually_ge_atTop 1,
    ratio_room hn hd,hw ε ha d hd,hx ε ha,hs] with n hi he hr hw' hh hs' v hv
  refine (hi hh.1 hh.2.1 he hs'.le hw' v hv).trans ?_
  calc
    _ ≤ G*(ε*N n)/⌊d*N n⌋₊ * ((N n:ℝ)/⌊d*N n⌋₊)^k := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ ε*N n)) hG.le)
        (Nat.cast_nonneg _)) (by positivity)
    _ = G*((N n:ℝ)/⌊d*N n⌋₊)^(k+1)*ε := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr.2.2 (k+1)) hG.le) ha.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
