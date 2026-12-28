module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Budget

/-! A continuous clock between the smaller and the larger cubes. Its
normalizing factor occurs twice in the ordered pair of time marks and once
in the size test on the first prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

variable {ν : Law} {V : Annulus} {N j v : ℕ} {p A : ℝ}

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ φ ψ : I → ℝ≥0∞} {q : I → ℝ} {B : (I → ℝ) → Set I}

/-- Multiplying the first weight scales the integral even if the next reading is arbitrary. -/
theorem first_scale (c : ℝ≥0∞) (Φ : I → Reading I) :
    mass g σ [fun x => c * φ x] Φ q = c * mass g σ [φ] Φ q := by
  simp only [Long.Cone.Order.mass,Long.Cone.Order.start,walk_cons,Long.Cone.Order.hop,mul_assoc,← Finset.mul_sum,mul_left_comm _ c,mul_div_assoc]

theorem two_scale (hq : 0 ≤ q) (hB : Seen B) (c : ℝ≥0∞) :
    part g σ [fun x => c * φ x] (fun x => c * φ x) τ B q =
      c^2 * part g σ [φ] φ τ B q := by
  have he (u : I) (r : I → ℝ) :
      (∑ y, (B r).indicator (fun y => c * φ y * beat g τ u y r) y) =
        c * ∑ y, (B r).indicator (fun y => φ y * beat g τ u y r) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Set.indicator_apply]
    split
    · exact mul_assoc ..
    · rw [mul_zero]
  rw [part,part,first_scale]
  rw [mass_congr g hq (Ψ := fun u r =>
      c * ∑ y, (B r).indicator (fun y => φ y * beat g τ u y r) y)
    (fun u r _ _ => he u r),mass_scale g (measurable_part g hB φ τ),sq,mul_assoc]

theorem two_under (hq : 0 ≤ q) (h : φ ≤ ψ) :
    part g σ [φ] φ τ B q ≤ part g σ [ψ] ψ τ B q := by
  unfold part
  refine (mass_under g hq (.cons h .nil)).trans (mass_mono g hq ?_)
  intro u r _ _
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [Set.indicator_apply]
  split
  · exact mul_le_mul_left (h y) _
  · exact le_rfl
end

theorem size_le (hν : IsFreeBoundaryState betaChi ν) (a : ↥(box N)) (hj : j ≤ v)
    (D : Set ↥(box N)) :
    (medium hν v (chart a) (fun _ => zero_le_one)).size D ≤ volume j D := by
  refine (size_card (medium hν v (chart a) (fun _ => zero_le_one))
    Finset.univ D (fun _ _ => Finset.mem_univ _)).trans_le ?_
  change ENNReal.ofReal
    (((Finset.univ.filter fun y : ↥(box N) => y ∈ D).card : ℝ) / ((2:ℝ)^v)^3) ≤ volume j D
  have hc : (Finset.univ.filter fun y => y ∈ D).card = D.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext
    simp
  rw [hc]
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,volume]
  exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hj) 3)) _

theorem window_support {x : Site} (h : ‖State.place v 0 x‖ ≤ 4) : x ∈ box (4*2^v) := by
  refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
  have hh := (PiLp.norm_apply_le (State.place v 0 x) i).trans h
  have hv : (0:ℝ) < 2^v := by positivity
  rw [State.Arrival.place_flat,sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos hv,div_le_iff₀ hv] at hh
  exact abs_le.mp (by exact_mod_cast hh)

theorem window_sandwich (hν : IsFreeBoundaryState betaChi ν) (V : Annulus) (j : ℕ)
    (a : ↥(box N)) :
    let v := j+depth V
    let φ : ↥(box N) → ℝ≥0∞ := (medium hν v (chart a) (fun _ => zero_le_one)).mark (cut 2 4)
    mark V j ≤ (fun x => ENNReal.ofReal (Contact.clock ν v) * φ x) ∧
      (fun x => ENNReal.ofReal (Contact.clock ν v) * φ x) ≤ tile V j N := by
  intro v φ
  have he (x : ↥(box N)) : ENNReal.ofReal (Contact.clock ν v) * φ x =
      ENNReal.ofReal (cut 2 4 (State.place v 0 x.val)) := by
    change ENNReal.ofReal (Contact.clock ν v) *
      ENNReal.ofReal (cut 2 4 (State.place v 0 x.val) / Contact.clock ν v) = _
    rw [← ENNReal.ofReal_mul (Contact.clock_pos hν _).le,
      mul_div_cancel₀ _ (Contact.clock_pos hν _).ne']
  constructor
  · intro x
    change mark V j x ≤ ENNReal.ofReal (Contact.clock ν v) * φ x
    rw [he x,mark,weight]
    split
    · rename_i hx
      have h : ‖State.place v 0 x.val‖ ≤ 2 :=
        State.Arrival.place_le (by rw [sub_zero]; exact box_in (box_room V j) hx)
      rw [cut_one (by norm_num : (2:ℝ) < 4) h,ENNReal.ofReal_one]
    · exact zero_le
  · intro x
    change ENNReal.ofReal (Contact.clock ν v) * φ x ≤ tile V j N x
    rw [he x,tile,weight]
    split
    · exact (ENNReal.ofReal_le_ofReal (cut_le ..)).trans_eq ENNReal.ofReal_one
    · rename_i hx
      have ht : 4 < ‖State.place v 0 x.val‖ := lt_of_not_ge (fun h => hx (window_support h))
      rw [cut_zero (by norm_num : (2:ℝ) < 4) ht.le,ENNReal.ofReal_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
