module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the scalar cost below exponent 25/8. The resulting eighth of a power
is needed when the probe is very close to the center. -/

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

structure Local (G : Rig ν) (f : Point 2 → ℝ) : Prop where
  source : PositiveSource f G.B
  holder : ∀ y, ‖y‖ ≤ 1 → |f y-f 0| ≤ G.V.H * ‖y‖^G.V.σ

def scalarFee (G : Rig ν) :=
  2 * |Short.scalar G.V.P G.V.T G.V.C +
    Short.fee G.V.P G.V.T G.V.C G.V.K G.V.H G.V.σ| +
      G.B * G.V.P.magnetic * G.V.Q

namespace Pair

variable (h : Pair F w G a q t b d x)
include h

theorem inside : b ≤ 1 := by linarith only [h.le,h.thin]

theorem regular (hf : Local G f) :
    Source.Cloud.Regular f (F.position 0) G.V.σ G.V.H b := by
  rw [Frame.position_zero]
  intro y hy
  rw [dist_zero_right] at hy ⊢
  exact hf.holder y (by linarith only [hy,h.le,h.small])

theorem estimate :
    F.endpointCost G.V.P G.V.T G.V.C G.V.K G.V.H G.V.σ a q t b d 0 0 ≤
      a * (scalarFee G * b^(-(25/8:ℝ))) := by
  have hp := h.pos
  have hd := hp.trans_le h.le
  have ha := h.chain.size
  have hc := counter_le h.chain h.counter
    ⟨h.inner.trans h.innerWall,le_refl b⟩ h.inside G.V.T
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha] at hc
  have hs : a*d^(-(3+q)) + exp (-(t/8)) ≤ 2*a*b^(-(25/8:ℝ)) := by
    have hv := h.le.trans (by linarith only [h.thin] : d ≤ 1)
    have hi := (rpow_le_rpow_of_exponent_ge hd (by linarith only [h.thin])
      (by linarith only [h.power] : -(25/8:ℝ) ≤ -(3+q))).trans
        (rpow_le_rpow_of_nonpos hp h.le (by norm_num))
    have hm := one_le_rpow_of_pos_of_le_one_of_nonpos hp hv (by norm_num : -(25/8:ℝ) ≤ 0)
    linarith only [h.chain.error,mul_le_mul_of_nonneg_left hi ha.le,
      mul_le_mul_of_nonneg_left hm ha.le]
  have hm : b^(-(1:ℝ)) * d^(-(3/4:ℝ)) ≤ b^(-(25/8:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp h.le
      (by norm_num : -(3/4:ℝ) ≤ 0)) (by positivity : 0 ≤ b^(-(1:ℝ)))).trans ?_
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_ge hp h.inside (by norm_num)
  have hB := G.V.field
  have hM := G.V.P.magnetic_pos
  have hQ : 0 ≤ G.V.Q := counter_nonneg ..
  unfold Frame.endpointCost Short.cost scalarFee
  conv_rhs => rw [add_mul,mul_add]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul (le_abs_self (Short.scalar G.V.P G.V.T G.V.C +
      Short.fee G.V.P G.V.T G.V.C G.V.K G.V.H G.V.σ)) hs (by positivity) (abs_nonneg _)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ G.B * G.V.P.magnetic))
    (by positivity : 0 ≤ d^(-(3/4:ℝ)))).trans ?_
  convert! mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ a*(G.B*G.V.P.magnetic*G.V.Q))
    using 1 <;> unfold Schedule.Q <;> ring

theorem scalar (hf : Local G f) :
    Paid (F.region 0 d) (F.site f) (actual F a w.u 0 0 f)
      (scalarFee G * b^(-(25/8:ℝ))) := by
  have he := ((h.chain.chain G.V.T).slice le_rfl h.inside).endpoint h.prepared h.wall
    h.thin G.V.exponent h.slow h.chain.sign h.chain.scale h.chain.small G.V.edge
    G.V.pos hf.source G.V.holder (h.regular hf) 0 ⟨h.inner,h.innerWall⟩
  have ha := h.chain.size
  refine (he.1.smul a⁻¹).mono ?_
  rw [abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
  exact h.estimate

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
