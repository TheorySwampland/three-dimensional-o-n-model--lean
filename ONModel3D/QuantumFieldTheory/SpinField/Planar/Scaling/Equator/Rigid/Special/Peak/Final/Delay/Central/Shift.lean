module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Tariff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Varying only the logarithmic length changes the scalar contact term.
The two magnetic insertions then have the same spatial cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

namespace Pair

variable (h : Pair F w G a q t b d x) (hk : Tariff G K)
include h hk

theorem shift_price (hf : Local G f) (hv : v ∈ Icc (0:ℝ) 1) (ho : ω 0 = v) :
    |Single.legMean F w.u f ω x - a*reading F w a x f| ≤
      K^5*a*v*b^(-(31/8:ℝ)) := by
  have hp := h.pos
  have hK := hk.pos
  have ha := h.chain.size
  have hb := G.V.field
  have hu := h.prepared.positive.trans_le h.inner
  have hi := Frame.insert_bounded (F := F) h.prepared.smooth
    (((h.chain.chain G.V.T) w.u ⟨h.inner,h.innerWall.trans h.inside⟩ w.u
      ⟨le_rfl,by linarith only [hu]⟩).prepared.scalar.bounded)
    hf.source.toCompactSource w.u 0 0
  let δ := codim F.ν (F.t+v) - codim F.ν F.t
  have he : F.insert w.u 0 f ω = F.insert w.u 0 f 0 - (δ*f 0) • F.point 0 := by
    rw [Frame.insert,Frame.insert,Frame.correction,Frame.correction,Frame.position_zero,ho,
      Pi.zero_apply,add_zero,sub_sub,← add_smul]
    congr 2
    unfold δ
    ring
  have hj := h.zero hk hf
  have hh := h.right hk hf
  rw [Single.legMean,cut_zero hu h.clear,zero_mul,sub_zero,reading,Source.Expansion.actual,Source.Cloud.leg,
    cov_smul,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,he,
    cov_sub (Frame.covered_weight h.prepared.smooth hf.source.toCompactSource)
      hi (hj.bounded.smul _) hh.bounded,cov_smul,sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_mul,abs_mul,abs_of_nonneg (hf.source.range 0).1]
  have h₁ : |δ| ≤ K*a*v :=
    (h.toReady.shift v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk.shift ha.le) hv.1)
  have h₂ : |cov F f (F.point 0) (F.point x)| ≤
      K * (K*b^(-(3/4:ℝ))) * (K*b^(-(3/4:ℝ))) :=
    ((h.pairing hf.source).cov hj hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk.pair (by positivity)) (by positivity))
  have hv' := hv.1
  refine (mul_le_mul (mul_le_mul h₁ ((hf.source.range 0).2.trans hk.source)
    (hf.source.range 0).1 (by positivity)) h₂ (abs_nonneg _) (by positivity)).trans ?_
  have hr : b^(-(3/4:ℝ))*b^(-(3/4:ℝ)) ≤ b^(-(31/8:ℝ)) := by
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_ge hp h.inside (by norm_num)
  convert! mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ K^5*a*v) using 1
  ring

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
