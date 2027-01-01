module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Local.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The center modulus is linear in the curvature for all positive chart parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}
open Single (Station reach fixed singleCost Regular)
variable {s : Schedule F.ν B} {n m k : ℕ} {Z E : ℝ} {v₀ : Point 2 → ℝ}
open Source.Strong (Placement)
open Source.Cloud (leg)
open StatisticalMechanics
variable {τ : ℝ}

def extend (s : Schedule ν B) (H : ℝ) : Schedule ν B :=
  {s with H := |H|, holder := abs_nonneg H}

theorem grow (s : Schedule ν B) : ∃ C > (0:ℝ), ∀ R ≥ (1:ℝ),
    singleCost (extend s R) ≤ C*R := by
  have hg := (Frame.CostGrowth.constant 1
    (Equator.Quiet.Profile.Insertion.Short.scalar s.P s.T s.C)).add
      (Frame.fee_growth s.P s.T s.C s.K s.σ)
  obtain ⟨C,hC,hc⟩ := hg
  let D := |B*s.P.magnetic| * s.Q
  have hd := Single.reach_pos s.T
  have hp : 0 < reach s.T ^ (-(4:ℝ)) := rpow_pos_of_pos hd _
  refine ⟨(2*C+|D|)*reach s.T^(-(4:ℝ)),by positivity,fun R hr => ?_⟩
  have hh := zero_le_one.trans hr
  have hi := hc R hr |R| 0 (by simp [abs_of_nonneg hh]) (by simpa)
  rw [pow_one] at hi
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hi zero_le_two)
    ((le_abs_self D).trans (le_mul_of_one_le_right (abs_nonneg _) hr))) hp.le)
    (le_of_eq (by dsimp only [extend]; ring))

theorem station_extend (h : Station F s n m k a q τ l u C Z E) (H : ℝ) :
    Station F (extend s H) n m k a q τ l u C Z E := by
  exact ⟨⟨h.mesh.base,h.mesh.size,h.mesh.price,h.mesh.sensor,h.mesh.cut,
    h.mesh.fine,h.mesh.threshold,h.mesh.cubic⟩,h.sensor,h.packing,h.separation,
    h.threshold,h.slice,h.sign,h.slow,h.holder,h.small,h.room,h.factor⟩

theorem cap_priced (h : Optics.Constants F.ν B) (hr : 1 ≤ R) (ht : 0 ≤ t) (hs : 0 ≤ σ) :
    PositiveSource (cap F R t σ) (budget B) := by
  have he := cap_positive h (zero_lt_one.trans_le hr) ht hs
  exact ⟨he.toCompactSource,fun y => ⟨(he.range y).1,
    (he.range y).2.trans (le_add_of_nonneg_right zero_le_two)⟩⟩

theorem price_all {s : Schedule F.ν (budget B)} (h : Optics.Constants F.ν B)
    (hp : Station F s n m k a q τ l u C Z E)
    (hg : ∀ R ≥ (1:ℝ), singleCost (extend s R) ≤ L*R)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) (hr : 1 ≤ R) (ht : 0 ≤ t) (hs : 0 ≤ σ) :
    |mean F a u ω (cap F R t σ)| ≤ L*(B*B^2)*max 1 σ := by
  let M := B*B^2*max 1 σ
  have hb := h.price.1
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hb)) (le_max_left ..)
  have hf := cap_priced h hr ht hs
  have hh : Single.Regular (extend s M) (cap F R t σ) := by
    intro y hy
    exact (cap_regular h hr ht hs y hy).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (le_max_right (1:ℝ) σ) (by positivity : 0 ≤ B*B^2)).trans (le_abs_self M)) (by positivity))
  have he := Frame.paid_mean s.P.free hp.mesh.base.smooth hf.toCompactSource hf.nonneg
    ((station_extend hp M).single hf hh hc)
  rw [Source.Cloud.leg,Source.Insertion.mean_smul,← div_eq_inv_mul] at he
  exact he.trans ((hg M hm).trans_eq (by unfold M; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
