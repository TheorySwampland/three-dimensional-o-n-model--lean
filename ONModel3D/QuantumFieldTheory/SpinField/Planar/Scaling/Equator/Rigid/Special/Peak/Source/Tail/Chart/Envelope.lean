module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Distant
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single integrable bound dominates the lattice readings in
both spatial variables. Near the sensor use compact convergence,
away from it use the tail price. -/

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

def chartMajorant (R T C B d : ℝ) (p : Coordinates) :=
  (1:ℝ) * (Metric.closedBall (0:Point 2) R).indicator (fun _ => (1:ℝ)) p.1.2 *
    ((Metric.closedBall (0:Point 2) T).indicator (fun _ => C) p.2 + B*weightTail d p.2)

theorem weightTail_integrable (hd : 0 < d) : Integrable (weightTail d) :=
  integrable_one_add_norm (by
    norm_num [Point]
    linarith only [hd] : (Module.finrank ℝ (Point 2):ℝ) < 3+d)

theorem chartMajorant_integrable (hd : 0 < d) (R T C B : ℝ) :
    Integrable (chartMajorant R T C B d) measure := by
  have hi (c l : ℝ) : Integrable ((Metric.closedBall (0:Point 2) l).indicator (fun _ => c)) :=
    (integrableOn_const (isCompact_closedBall _ l).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have ht : Integrable (fun _ => (1:ℝ)) duration := integrable_const _
  exact (ht.mul_prod (hi 1 R)).mul_prod ((hi C T).add ((weightTail_integrable hd).const_mul B))

theorem PowerTail.dominated (hD : PowerTail u F w a τ σ n h)
    (he : Separated u P F w a τ σ t s h) (hF : Prepared u F w)
    (hu : (u : Filter ℕ) ≤ atTop) (ht : Tendsto τ u (𝓝 t))
    (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s) (hε : 0 < ε) (H : WindowBound n)
    (hh' : h < H.δ) :
    ∃ g : Coordinates → ℝ, Integrable g measure ∧
      ∀ᶠ i in u, ∀ᵐ p ∂measure, ‖body (F i) (w i) (a i) (τ i) (σ i) ε n h p‖ ≤ g p := by
  obtain ⟨d,hd,R,_,T,_,B,hB,hb⟩ := hD.distant hF hu ht hs hp H ε
  have hl := he.varying hF ht hs hp hε H hh' (Metric.closedBall 0 R) (Metric.closedBall 0 T)
  obtain ⟨C,hC,hc⟩ := hl.bounded_on hu
    ((isCompact_Icc.prod (isCompact_closedBall ..)).prod (isCompact_closedBall ..))
  refine ⟨_,chartMajorant_integrable hd R T C B,?_⟩
  filter_upwards [hb,hc] with i hi hi'
  have hm : ∀ᵐ p ∂measure, p.1.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae time_inside)
  filter_upwards [hm] with p hv
  obtain ⟨⟨v,x⟩,y⟩ := p
  obtain ⟨hx,hy⟩ := hi v hv x y
  simp only [chartMajorant,one_mul,Real.norm_eq_abs]
  by_cases hX : x ∈ Metric.closedBall (0:Point 2) R
  · rw [indicator_of_mem hX,one_mul]
    by_cases hY : y ∈ Metric.closedBall (0:Point 2) T
    · rw [indicator_of_mem hY]
      exact (hi' _ ⟨⟨hv,hX⟩,hY⟩).trans
        (le_add_of_nonneg_right (mul_pos hB (weightTail_pos _ _)).le)
    rw [indicator_of_notMem hY,zero_add]
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hY
    exact hy hY.le
  rw [indicator_of_notMem hX,zero_mul]
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hX
  rw [hx hX,abs_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
