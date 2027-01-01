module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Edge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The variation of the cutoff contributes a second term of the
same order. Neither term differentiates the lattice insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile (gain amp amp_pos amp_ratio gain_pos)
open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource cut_one cut_smooth cut_compact)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {G : Frame} {B L : ℝ}

open Equator.Quiet.Profile.Insertion (Edge edge)
open Equator.Quiet.Profile (codim)

def fieldCost (K B C H : ℝ) :=
  C * (B^2*(4*lengthCost K)^3) * (2*K^2) + H * sourcePrice B K

theorem Units.field_lipschitz (h : Units t s x v K) (hν : IsFreeBoundaryState betaChi G.ν)
    (hb : scalePrice G.ν B) (ha : ∀ T, |codim G.ν T| ≤ C) (he : Edge H) (hh : 0 < H)
    (hL : 1 ≤ L) {p q : Point 2} (hp : dist p q ≤ 1) :
    |G.source (cut L) (lengthLog t s x v) p - G.source (cut L) (lengthLog t s x v) q| ≤
      fieldCost K B C H * chartDecay q * dist p q := by
  let g := fun y => gain G.ν G.t (exp (lengthLog t s x v y))
  have hm : |cut L p-cut L q| ≤ H * dist p q := by
    rw [dist_eq_norm]
    exact (he _ (zero_lt_one.trans_le hL) p q).trans
      (mul_le_mul_of_nonneg_right (div_le_self hh.le hL) (norm_nonneg _))
  have hg : 0 < g q := gain_pos (exp_pos _)
  have hd := h.gain_slope hν hb ha G.t hp
  have hk : |cut L p| ≤ 1 := by
    rw [abs_of_nonneg (cut_mem _ _).1]
    exact (cut_mem _ _).2
  change |cut L p*g p - cut L q*g q| ≤ _
  rw [show cut L p*g p-cut L q*g q = cut L p*(g p-g q) + (cut L p-cut L q)*g q by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hg]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hk).trans hd)
    (mul_le_mul hm (h.gain_price hb G.t q) hg.le (mul_nonneg hh.le dist_nonneg))).trans_eq
    (by unfold fieldCost chartDecay; ring)

theorem chart_lipschitz (hν : IsFreeBoundaryState betaChi ν) (hb : scalePrice ν B)
    (hK : 1 ≤ K) :
    ∃ C > (0:ℝ), ∀ {G : Frame}, G.ν = ν →
      ∀ {t s x v}, Units t s x v K → ∀ L ≥ (1:ℝ), ∀ p q : Point 2, dist p q ≤ 1 →
        |G.source (cut L) (lengthLog t s x v) p - G.source (cut L) (lengthLog t s x v) q| ≤
          C * chartDecay q * dist p q := by
  obtain ⟨H,hh,he⟩ := edge
  obtain ⟨A,ha,hc⟩ := codim_bound hν
  have hs := sourcePrice_pos hb.1 hK
  have hl := zero_lt_one.trans_le (lengthCost_one hK)
  refine ⟨fieldCost K B A H,by unfold fieldCost; positivity,?_⟩
  intro G hG t s x v h L hL p q hp
  subst ν
  exact h.field_lipschitz hν hb hc he hh hL hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
