module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Magnetic
import Mathlib.Tactic.FieldSimp

/-! Use both real coordinates at each endpoint. The pointwise
precision budget of the three combined panels costs a factor of six.
The resulting information estimate is uniform in the finite graph. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Ramp (Panel)
open Window.Prediction (Profile)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M D C ν : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {L R Y : Panel}

structure Calibration (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C ν : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi μ
  one : 1 ≤ D
  profile : Profile (fun t => D * Window.Prediction.magnetic μ t) C ν
  upper : ∀ t, arm betaChi (box t) 0 ≤ D * Window.Prediction.magnetic μ t

structure Scale (D C ν N M : ℝ) (m : ℕ) : Prop where
  large : 1 ≤ N
  price : 0 ≤ M
  radius : 16 * N ≤ m
  cost : Critical.pointDecayConstant ≤ m
  small : 2 * (6 * M * D^2) * C^2 ≤ Profile.tolerance C ν * m

variable (l : L.support ⊆ Λ) (u : R.support ⊆ Λ) {K : Type} [Fintype K] (B : Channel ↥Λ K)

def reports (X h k : ℝ) :=
  B.join ((panel L X l).line (panel R X u) h k)

theorem reports_nonneg (X h k : ℝ) (hb : ∀ i, 0 ≤ B.amp i) (i) : 0 ≤ (reports l u B X h k).amp i := by
  rcases i with i | i | i
  · exact hb _
  · exact mul_nonneg (Real.sqrt_nonneg _) (panel_nonneg ..)
  exact mul_nonneg (Real.sqrt_nonneg _) (panel_nonneg ..)

theorem reports_price {X h k : ℝ} (hx : 0 < X) (hm : 0 ≤ M)
    (hl : L.Fits U M) (hu : R.Fits V M) (hv : ∀ z, B.price z ≤ 2 * (M/X))
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hk : k ∈ Set.Icc (0:ℝ) 1) (x : ↥Λ) :
    (reports l u B X h k).price x ≤ 6 * M / X := by
  rw [reports,Channel.price_join,Channel.line,Channel.price_join,Channel.price_scale,
    Channel.price_scale, Real.sq_sqrt hh.1, Real.sq_sqrt hk.1]
  refine (add_le_add (hv x)
    (add_le_add ((mul_le_of_le_one_left ((panel L X l).price_nonneg x) hh.2).trans
      (panel_price _ _ _ hx hm hl x))
      ((mul_le_of_le_one_left ((panel R X u).price_nonneg x) hk.2).trans
        (panel_price _ _ _ hx hm hu x)))).trans_eq ?_
  ring

def coefficient (C D M : ℝ) (m r : ℕ) :=
  (256 * expense C m ^ 2) * (M * D^2 / ((r:ℝ)+1)^3)^2

theorem coefficient_nonneg (C D M : ℝ) (m r : ℕ) :
    0 ≤ coefficient C D M m r := by unfold coefficient; positivity

theorem pair (a : Calibration μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (hl : L.Fits g.left.band M) (hu : R.Fits g.right.band M)
    (hb : ∀ i, 0 ≤ B.amp i) (hv : ∀ z, B.price z ≤ 2 * (M / boxSum μ r))
    (ht : move c (box (4*r)) ⊆ Λ)
    {h k : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (hk : k ∈ Set.Icc (0:ℝ) 1) (hd : 1 ≤ H)
    (i : ↥L.support × Fin 2) (j : ↥R.support × Fin 2) :
    ((panel L (boxSum μ r) l).amp i * (panel R (boxSum μ r) u).amp j)^2 *
      (reports l u B (boxSum μ r) h k).moment (freeGraph betaChi_pos.le Λ) (observedSites Λ S)
        i.2 j.2 ⟨i.1.val, l i.1.property⟩ ⟨j.1.val, u j.1.property⟩ 2 ≤
      coefficient C D M m r * risk r S H (fun x y => miss μ S x y Λ) i.1.val j.1.val := by
  have hx := boxSum_pos a.free r
  have hD := zero_lt_one.trans_le a.one
  have vg := Window.Prediction.volume a.free D r
  have hg : boxSum μ r ≤ ((r:ℝ)+1)^3 * (D * Window.Prediction.magnetic μ r)^2 := by
    rw [vg]
    exact le_mul_of_one_le_left hx.le (one_le_pow₀ a.one)
  let A := reports l u B (boxSum μ r) h k
  let x : ↥Λ := ⟨i.1.val, l i.1.property⟩
  let y : ↥Λ := ⟨j.1.val, u j.1.property⟩
  have hm := s.price
  have he : ∀ z, A.price z ≤ 6 * M * D^2 / (((r:ℝ)+1)^3 * (D * Window.Prediction.magnetic μ r)^2) := by
    intro z
    rw [vg,mul_comm (D^2)]
    exact (reports_price l u B hx hm hl hu hv hh hk z).trans_eq
      (mul_div_mul_right _ _ (pow_ne_zero 2 hD.ne')).symm
  have hc := lattice_second (S := S) a.free a.profile a.upper g s.large hw hr s.radius s.cost hg ht
    A (reports_nonneg l u B _ _ _ hb) (show 0 ≤ 6 * M * D^2 by positivity) he s.small hd x y
    (hl.1 i.1.property) (hu.1 j.1.property) i.2 j.2
  have hb : ((panel L (boxSum μ r) l).amp i * (panel R (boxSum μ r) u).amp j)^2 ≤
      (M / boxSum μ r)^2 := by
    rw [mul_pow, sq (M / _)]
    exact mul_le_mul (panel_sq L _ l hx hl i) (panel_sq R _ u hx hu j)
      (sq_nonneg _) (div_nonneg hm hx.le)
  have hp : 0 ≤ A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ S) i.2 j.2 x y 2 :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul hb hc hp (sq_nonneg _)).trans_eq ?_
  change _ = coefficient C D M m r * risk r S H (fun a b => miss μ S a b Λ) x.val y.val
  rw [risk,miss_at,← mul_assoc]
  congr 1
  rw [coefficient,mul_pow D (Window.Prediction.magnetic μ r), Window.Prediction.magnetic_sq a.free]
  field_simp

def info (μ : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (S : Finset Site) :=
  B.info (panel L (boxSum μ r) l) (panel R (boxSum μ r) u)
    (freeGraph betaChi_pos.le Λ) (observedSites Λ S)

theorem finite_info_base (a : Calibration μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (hl : L.Fits g.left.band M) (hu : R.Fits g.right.band M)
    (hb : ∀ i, 0 ≤ B.amp i) (hv : ∀ z, B.price z ≤ 2 * (M / boxSum μ r))
    (ht : move c (box (4*r)) ⊆ Λ)
    (hd : 1 ≤ H) {Q : ℝ} (ho : ∃ K : Finset (Site × Site), S = K.biUnion rect ∧ (K.card : ℝ) ≤ Q) :
    info l u B μ r S ≤
      2 * coefficient C D M m r * (H^25 * (∑ x ∈ L.support, ∑ y ∈ R.support, miss μ S x y Λ)
        + 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H) := by
  rw [show 2 * coefficient C D M m r = 4 * coefficient C D M m r / 2 by ring,
    div_mul_eq_mul_div]
  refine Channel.info_le _ _ _ _ _ fun h hh k hk => ?_
  unfold Channel.total
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    pair (S := S) l u B a s g hw hr hl hu hb hv ht hh hk hd i j).trans ?_
  simp only [← mul_sum]
  rw [site_pair_sum,← mul_assoc, mul_comm (coefficient C D M m r)]
  have hr' : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith only [s.large,hr])
  exact mul_le_mul_of_nonneg_left
    (risk_sum hr' hd (hl.1.trans (band_cover g.left)) (hu.1.trans (band_cover g.right)) ho _)
    (mul_nonneg (by norm_num) (coefficient_nonneg ..))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
