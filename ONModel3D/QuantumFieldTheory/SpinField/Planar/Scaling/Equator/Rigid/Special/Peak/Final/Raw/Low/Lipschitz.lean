module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The coefficient divided by curvature costs a single power of
radius. Its difference also gains the rescaled curvature increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open scoped ContDiff
open Leibniz (Bounded)
open Equator.Quiet.Profile.Insertion (cut)

namespace Amplitude

theorem regular_window (P : Tile) (W : Point 2 → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (P.amplitude W i)) (i : Fin 3) :
    ContDiff ℝ ∞ (P.amplitude (fun y => W y/P.s) i) := by
  have he : P.amplitude (fun y => W y/P.s) i = fun x => P.amplitude W i x / P.s := by
    funext x
    unfold Tile.amplitude
    ring
  rw [he]
  exact (hw i).div_const _

theorem price :
    ∃ C > (0:ℝ), ∀ {d u R ℓ x}, Box d u R ℓ x →
      (tile d u R x).AmplitudeBound (window d R) (C*R) := by
  obtain ⟨C,hC,h⟩ := Angular.sector_bound
  refine ⟨C*6^6*20,by positivity,?_⟩
  intro d u R ℓ x b
  let P := tile d u R x
  have ha := h b.patch b.positive b.center.2 d.n
  have hh : Angular.magnitude P/d.s ≤ 6^6*20*R := by
    have hs := b.curvature_pos
    have hd : 1 ≤ D d.s x := le_add_of_nonneg_right (Q_nonneg hs.le x)
    have he := exp_le_one_iff.mpr (neg_nonpos.mpr b.valid.time.1)
    have hp := pow_pos (one_pos.trans_le b.speed.1) 6
    change P.speed^6*d.s*exp (-d.t)*‖x‖ / D d.s x/d.s ≤ _
    rw [div_le_iff₀ hs]
    refine (div_le_self (by positivity) hd).trans ?_
    have hi := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans b.speed.1) b.speed.2 6) hs.le)
      he (exp_pos _).le (by positivity)
    exact (mul_le_mul hi b.center.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  intro i
  have hm := (ha i).1
  refine ⟨regular_window _ _ (fun i => (ha i).1) _,?_⟩
  intro v hv
  have he : P.amplitude (window d R) i =
      fun v => d.s⁻¹*P.amplitude (Angular.sector d.s d.n R) i v := by
    funext y
    unfold Tile.amplitude window
    ring
  have hg : Angular.Budget (P.amplitude (Angular.sector d.s d.n R) i) v
      (C*Angular.magnitude P) := ⟨hm,(ha i).2 v hv⟩
  have hz := (hg.scale (inv_pos.mpr b.curvature_pos).le).bound
  change Bounded (P.amplitude (window d R) i) v 6 _
  rw [he]
  intro j hj V hV
  refine (hz j hj V hV).trans ?_
  rw [mul_left_comm,inv_mul_eq_div]
  linarith only [mul_le_mul_of_nonneg_left hh hC.le]

variable {d' : Data}

theorem distance (_b : Box d u R ℓ x) (b' : Box d' u R ℓ x)
    (ht : d.t = d'.t) (hs : d'.s ≤ d.s) (v : Point 2) :
    dist (data d u R ℓ x v) (data d' u R ℓ x v) ≤ d.s*ℓ^2 := by
  simp only [data,ht,Prod.dist_eq,dist_self,Real.dist_eq]
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hs (sq_nonneg ℓ)))]
  have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg ℓ)
  simp only [max_eq_right (sub_nonneg.mpr ht)]
  exact sub_le_self _ (mul_nonneg b'.curvature_pos.le (sq_nonneg ℓ))

theorem change_bound :
    ∃ C ≥ (1:ℝ), ∀ {d d' u R ℓ x}, Box d u R ℓ x → Box d' u R ℓ x →
      deep d → deep d' → d.t = d'.t → d'.s ≤ d.s → 10^6*d.s ≤ R →
      ∀ i (v : Point 2), ‖v‖ ≤ 1 → Bounded
        ((tile d u R x).amplitude (window d R) i -
          (tile d' u R x).amplitude (window d' R) i) v 6 (C*R*(d.s*ℓ^2)) := by
  choose K hK hk using fun i => Source.Gate.uniform (regular i)
    (R := 20) (by norm_num) 6
  obtain ⟨C,hc⟩ := (finite_range K).bddAbove
  have h (i : Fin 3) : K i ≤ C := hc (mem_range_self i)
  obtain ⟨_,_,ha⟩ := price
  refine ⟨C,(hK 0).trans (h 0),?_⟩
  intro d d' u R ℓ x b b' hd hd' ht hs hr i v hv
  refine bounded_diff ((ha b i).1) ((ha b' i).1) ?_
  intro j hj V hV
  rw [exact_derivative b hd hr,exact_derivative b' hd' (by linarith only [hs,hr]),
    ← mul_sub,abs_mul,abs_of_pos b.positive]
  have he := (hk i j hj _ (norm_le b hv) V hV).2 _ (norm_le b' hv)
  rw [mul_comm C R,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul (h i) (distance b b' ht hs v)
    dist_nonneg (zero_le_one.trans ((hK i).trans (h i))))) b.positive.le

end Amplitude
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
