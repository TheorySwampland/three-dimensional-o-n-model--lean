module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Oscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All active chart parameters on the given mixed table share the
same bounds. The probe width is fixed before the lattice limit. -/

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

variable {X : ℕ → Observable} {m : ℕ → ℝ}

theorem chart_data (A : Mixed.Table u ν (Cloud.time F) X) (hs : Cloud.Setup u F ν X)
    (H : WindowBound n) (hh : 0 < h) (hh' : h ≤ H.δ/2)
    (ht : Tendsto τ u (𝓝 t)) (hσ : Tendsto σ u (𝓝 s)) (hp : 0 < s)
    (hf : Tendsto (fun i => (w i).f) u atTop) (hm : Tendsto m u atTop)
    (hd : d ∈ Icc (0:ℝ) (1/8)) (hw : ∀ i, (w i).L = exp (d*m i)) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ᶠ i in u, ∀ v ∈ Icc (0:ℝ) 1, ∀ x,
      Cap.window n (atPoint (σ i) x) ≠ 0 →
      ChartData (F i) (w i) (m i) C r (lengthLog (τ i) (σ i) x v)
        (direction (τ i) (σ i) h x v) := by
  obtain ⟨K,_,hk⟩ := units hs.large ht hσ hp H
  obtain ⟨B,hb⟩ := scale_price hs.free
  let J := max 1 K
  have hj : 1 ≤ J := le_max_left ..
  have hu : ∀ᶠ i in u, ∀ v ∈ Icc (0:ℝ) 1, ∀ x, Cap.window n (atPoint (σ i) x) ≠ 0 →
      Units (τ i) (σ i) x v J := by
    filter_upwards [hk] with i hi v hv x hx
    have he := hi v hv x hx
    rw [show J = K from max_eq_right he.one]
    exact he
  obtain ⟨r,hr,R,_,B₁,_,ha⟩ := annular_direction H hh hh' (zero_lt_one.trans_le hj)
  obtain ⟨B₂,_,hb₂⟩ := codim_bound hs.free
  obtain ⟨B₃,_,hb₃⟩ := chart_lipschitz hs.free hb hj
  obtain ⟨B₄,h₄,hb₄⟩ := capSource_mass A hs hf (sourcePrice_pos hb.1 hj)
  let D := sourcePrice B J
  let E := log (lengthCost J) + 2 * log 2
  let C := max (max (max R B₁) (max B₂ B₃)) (max B₄ (max D E))
  have he : R ≤ C ∧ B₁ ≤ C ∧ B₂ ≤ C ∧ B₃ ≤ C ∧ B₄ ≤ C ∧ D ≤ C ∧ E ≤ C := by
    have eq : max (max (max R B₁) (max B₂ B₃)) (max B₄ (max D E)) ≤ C := le_rfl
    simp only [max_le_iff,and_assoc] at eq
    exact eq
  obtain ⟨hr',h₁',h₂',h₃',h₄',hD,hE⟩ := he
  refine ⟨C,h₄.trans h₄',r,hr,?_⟩
  filter_upwards [hu,hb₄,hf.eventually_ge_atTop 1,hm.eventually_ge_atTop 0,
    hm.eventually_ge_atTop (4*(log (lengthCost J) + 2*log 5))] with i hi hM hL hm' hM' v hv x hx
  have hy := hi v hv x hx
  have hν : IsFreeBoundaryState betaChi (F i).ν := by rw [hs.state]; exact hs.free
  have hb' : scalePrice (F i).ν B := by rw [hs.state]; exact hb
  have hf' := hy.positive_source hν hb' (zero_lt_one.trans_le hL)
  have hs' := ha hy hx
  refine ⟨⟨hf'.toCompactSource,fun p =>
    ⟨(hf'.range p).1,(hf'.range p).2.trans hD⟩⟩,
    (hM _ hf'.toCompactSource hf'.nonneg (hy.capSource_le hb' _)).trans h₄',
    fun p => (hy.field_le hb' _ p).trans (mul_le_mul_of_nonneg_right hD (chartDecay_pos p).le),
    fun y p hy' => (hb₃ (hs.state i) hy _ hL y p hy').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃' (chartDecay_pos p).le) dist_nonneg),
    ⟨fun y => (hs'.price y).trans h₁',fun y hy' =>
      ⟨(hs'.support y hy').1,(hs'.support y hy').2.trans hr'⟩⟩,
    fun T => by rw [hs.state]; exact (hb₂ T).trans h₂',fun y hy' => ?_,
    fun y hy' => (hy.outer_length hy').trans (add_le_add hE le_rfl)⟩
  rw [hw] at hy'
  exact hy.in_window hM' hm' hd.1 (by linarith only [hd.2]) hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
