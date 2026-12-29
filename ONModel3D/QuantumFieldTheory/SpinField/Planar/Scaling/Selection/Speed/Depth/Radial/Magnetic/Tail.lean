module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Bound
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cofinitely small weighted observations turn coordinate convergence
into a table-norm limit. Formal restriction to a fixed scalar arc
retains the eventual bounds of each coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Tail

open Filter Asymptotics
open Chain.Scale
open scoped Topology Chain.Scale.Nearby

variable {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter σ}

/-- One finite set contains all coordinates whose common tail bound is
too large. On that set use the finitely many pointwise limits. -/
theorem limit {A : Type} [l.NeBot]
    {c : Letter.Pattern A → ℝ} {X : Letter.Pattern A → E}
    (M : (E →L[ℝ] ℝ) →L[ℝ] Nearby.TableSpace A)
    (hM : ∀ Y x, M Y x = c x * Y (X x))
    (hc : Tendsto (fun x => c x * ‖X x‖) cofinite (𝓝 0))
    {p : σ → E →L[ℝ] ℝ} (hp : ∃ B : ℝ, ∀ᶠ s in l, ‖p s‖ ≤ B)
    {z : Nearby.TableSpace A}
    (hz : ∀ x, Tendsto (fun s => M (p s) x) l (𝓝 (z x))) :
    Tendsto (fun s => M (p s)) l (𝓝 z) := by
  obtain ⟨B,hB⟩ := hp
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hp' : ∀ᶠ s in l, ∀ x, ‖M (p s) x‖ ≤ C * ‖c x * ‖X x‖‖ := by
    filter_upwards [hB] with s hs x
    rw [hM,norm_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖c x‖ * ‖p s (X x)‖ ≤ ‖c x‖ * (C * ‖X x‖) :=
        mul_le_mul_of_nonneg_left (((p s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hs.trans (le_max_left _ _)) (norm_nonneg _))) (norm_nonneg _)
      _ = C * (‖c x‖ * ‖X x‖) := mul_left_comm _ _ _
  have hlim (x) : ‖z x‖ ≤ C * ‖c x * ‖X x‖‖ :=
    le_of_tendsto (hz x).norm (hp'.mono fun _ h => h x)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let U := {x : Letter.Pattern A | ‖c x * ‖X x‖‖ < ε/(4*C)}
  have hU : Uᶜ.Finite := mem_cofinite.mp (by
    have hh : 0 < ε/(4*C) := div_pos hε (mul_pos (by norm_num) hC)
    have ht : Tendsto (fun x => ‖c x * ‖X x‖‖) cofinite (𝓝 0) := by
      simpa only [norm_zero] using hc.norm
    exact ht.eventually_lt_const hh)
  have hfinite : ∀ᶠ s in l, ∀ x ∈ Uᶜ, ‖M (p s) x-z x‖ < ε/2 :=
    hU.eventually_all.mpr fun x _ =>
      (tendsto_iff_norm_sub_tendsto_zero.mp (hz x)).eventually_lt_const (half_pos hε)
  filter_upwards [hp',hfinite] with s hs hfin
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => ?_)
    (half_lt_self hε)
  change ‖M (p s) x-z x‖ ≤ ε/2
  by_cases hx : x ∈ U
  · have hu : ‖c x * ‖X x‖‖ < ε/(4*C) := hx
    have hsmall : C * ‖c x * ‖X x‖‖ ≤ ε/4 := calc
      _ ≤ C * (ε/(4*C)) := mul_le_mul_of_nonneg_left hu.le hC.le
      _ = ε/4 := by field_simp [hC.ne']
    exact (norm_sub_le _ _).trans
      ((add_le_add ((hs x).trans hsmall) ((hlim x).trans hsmall)).trans_eq (by ring))
  · exact (hfin x hx).le

/-- Restriction to a fixed arc preserves an eventual bound at every
fixed order, including the constant coefficient. -/
theorem arc_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {raw : σ → FormalMultilinearSeries ℝ X (E →L[ℝ] ℝ)}
    (hraw : Meet.BoundedCoeff l raw) (v : FormalMultilinearSeries ℝ ℝ X) (k : ℕ) :
    ∃ B : ℝ, ∀ᶠ s in l, ‖((raw s).comp v).coeff k‖ ≤ B := by
  have hv : Meet.BoundedCoeff l (fun _ : σ => v) :=
    fun n => IsBigO.of_bound ‖v n‖ (.of_forall fun _ => by simp)
  obtain ⟨B,hB⟩ := isBigO_iff.mp (Path.Series.bounded_comp hv hraw k)
  refine ⟨B,hB.mono fun s hs => ?_⟩
  change ‖((raw s).comp v) k (fun _ => (1:ℝ))‖ ≤ B
  exact (((raw s).comp v) k).le_opNorm _ |>.trans
    (by simpa only [norm_one,Finset.prod_const_one,mul_one] using hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Tail
end
