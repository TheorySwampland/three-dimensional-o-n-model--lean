module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Bound

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Polynomial

/-!
# Cost of a uniform source on the support of a magnetic word
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace

open Construction Construction.WallGate NonGaussian PhaseDiagram LayerBridge
open LayerBridge.Twist (graphWeight)
open Critical (mem_box_norm)

variable {Ω : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r R : ℕ} {y : Site} {C : ℝ}

def trial (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (y : Site) (C : ℝ) :=
  clip (move y (box (18*r))) (fun _ => C / Report.unit ν r)

theorem trial_nonneg (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hC : 0 ≤ C) :
    0 ≤ trial ν r y C :=
  fun _ => ite_nonneg (div_nonneg hC (Report.unit_pos hν hr).le) le_rfl

theorem trial_le (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hC : 0 ≤ C)
    (x : Site) : trial ν r y C x ≤ C / Report.unit ν r := by
  unfold trial clip
  split
  · exact le_rfl
  · exact div_nonneg hC (Report.unit_pos hν hr).le

theorem inside {i : Site} (hi : i ∈ move y (box (18*r))) :
    move i (box (8*r)) ⊆ move y (box (128*r)) := by
  intro z hz
  obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hi
  obtain ⟨w,hw,hw'⟩ := Finset.mem_map.mp hz
  change y + v = i at he
  change i + w = z at hw'
  rw [← hw', ← he, add_assoc, mem_move]
  exact Shell.Arm.move_subset hv (by omega) ((mem_move v w).mpr hw)

theorem trial_cost (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ (y : Site) (Ω : Finset Site)
      (o : ↥Ω) (L : ↥(incidentBonds Ω) → ℝ), 0 ≤ L → L ≤ XY.freeCoupling betaChi Ω Ω →
      ∀ H : Site → ℝ, 0 ≤ H → (∀ z ∈ move y (box (128*r)), H z = 0) →
      let W := graphWeight (first o) (last o) L
      Z W (H + trial ν r y C) ≤ D * Z W H := by
  obtain ⟨A, ha, hm⟩ := magnetization hν ht
  refine ⟨Real.exp (37^3 * C * (A+C)), Real.exp_pos _, ?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with r h rpos
  intro y Ω o L hL hle H hH hz W
  let G := trial ν r y C
  let B := move y (box (18*r))
  have hg : 0 ≤ G := trial_nonneg hν rpos hC.le
  have hu := Report.unit_pos hν rpos
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr rpos
  have hs (i : ↥Ω) (hi : i.val ∈ B) : m W (H+G) i ≤ (A+C) * Report.unit ν r / (r:ℝ)^3 := by
    refine h i.val Ω o L hL hle (H+G) (add_nonneg hH hg) C hC.le ?_ i ?_
    · intro x hx
      rw [Pi.add_apply, hz x (inside hi hx), zero_add]
      exact trial_le hν rpos hC.le x
    · simpa using (mem_move i.val 0).mpr
        (show (0:Site) ∈ box (4*r) from mem_box_norm.mpr (by simp))
  let c := C * (A+C) / (r:ℝ)^3
  have hc : 0 ≤ c := by unfold c; positivity
  have hcard : (B.card : ℝ) ≤ 37^3 * (r : ℝ)^3 := by
    have hm : B.card ≤ 37^3 * r^3 := by
      unfold B
      rw [move, Finset.card_map, PhaseDiagram.Pressure.box_card,
        ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hm
  apply Dose.comparison
  simp only [Pi.add_apply, add_sub_cancel_left]
  calc
    _ ≤ ∑ _ ∈ region Ω B, c := by
      rw [region, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i.val ∈ B
      · rw [ite_eq_left hi]
        have hb : G i.val ≤ C / Report.unit ν r := trial_le hν rpos hC.le i.val
        exact (mul_le_mul_of_nonneg_left (hs i hi) (hg _)).trans
          ((mul_le_mul_of_nonneg_right hb
            (by positivity : 0 ≤ (A+C) * Report.unit ν r / (r:ℝ)^3)).trans_eq
              (by unfold c; field_simp))
      · have he : trial ν r y C i.val = 0 := ite_eq_right hi
        rw [ite_eq_right hi, he, zero_mul]
    _ ≤ ∑ _ ∈ B, c := region_sum Ω B (fun _ => c) (fun _ => hc)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard hc).trans_eq ?_
      unfold c
      field_simp

def window (Ω : Finset Site) (y : Site) (r : ℕ) (w : Site → ℝ) (i : ↥Ω) : ℝ :=
  clip (move y (box (18*r))) (fun z => w (z-y)) i.val

theorem sample_leg (h : move y (box (18*r)) ⊆ Ω) (w : Site → ℝ) (k : Fin (2 : ℕ+))
    (η : Pattern 2 Ω) :
    sample Ω (fun σ => Signal.field (box (18*r)) w k
      (QFTInfra.Lattice.MaximalCorrelation.translate y σ)) (XY.points _ η) =
      leg k (window Ω y r w) (fun i => (η i).val) := by
  let D := move y (box (18*r))
  let H := clip D (fun x => w (x-y))
  let σ := fillRegion Ω (exterior 0) η
  rw [sample, Homeomorph.symm_apply_apply]
  change (∑ x ∈ box (18*r), w x * (σ (y + x)).val k) = _
  calc
    _ = ∑ x ∈ D, H x * (σ x).val k := by
      rw [show D = move y (box (18*r)) from rfl, move, Finset.sum_map]
      refine Finset.sum_congr rfl fun x hx => ?_
      change w x * (σ (y + x)).val k = H (y+x) * _
      have hy : y + x ∈ D := (mem_move y x).mpr hx
      rw [show H (y+x) = w (y+x-y) from ite_eq_left hy, add_sub_cancel_left]
      rfl
    _ = ∑ x ∈ Ω, H x * (σ x).val k := Finset.sum_subset h fun x _ hx =>
      by rw [show H x = 0 from ite_eq_right hx, zero_mul]
    _ = _ := by
      rw [← Finset.sum_coe_sort]
      unfold leg
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : σ i.val = η i := by simp [σ, fillRegion]
      rw [he]
      rfl

theorem sample_word (h : move y (box (18*r)) ⊆ Ω) (P : Monomial r) (η : Pattern 2 Ω) :
    sample Ω (fun σ => P.eval (QFTInfra.Lattice.MaximalCorrelation.translate y σ)) (XY.points _ η) =
      word P.color (fun j => window Ω y r (P.weight j)) Finset.univ (fun i => (η i).val) := by
  unfold sample Monomial.eval word
  exact Finset.prod_congr rfl fun j _ => sample_leg h (P.weight j) (P.color j) η

theorem sample_mean {E : Type} [Fintype E]
    (x z : E → ↥Ω) (L : E → ℝ) (a b : Site → ℝ)
    (h : move y (box (18*r)) ⊆ Ω) (P : Monomial r) :
    Twist.average (Positive.tilt (graphWeight x z L) a b)
      (sample Ω (fun σ => P.eval (QFTInfra.Lattice.MaximalCorrelation.translate y σ))) =
      LeeYang.mean (Positive.Plane.action x z L (Positive.values Ω a) (Positive.values Ω b))
        (fun η => word P.color (fun j => window Ω y r (P.weight j)) Finset.univ
          (fun i => (η i).val)) := by
  rw [Positive.average_tilt]
  exact congrArg _ (funext (sample_word h P))

theorem window_bound {d : ℕ} {P : Monomial r} (hp : P.Bound ν d C)
    (Ω : Finset Site) (y : Site) (j : Fin P.degree) (i : ↥Ω) :
    |window Ω y r (P.weight j) i| ≤ Positive.values Ω (trial ν r y C) i := by
  unfold Positive.values window trial clip
  split
  · exact hp.weight j _
  · rw [abs_zero]

theorem response {E : Type} [Fintype E] (x z : E → ↥Ω) (L : E → ℝ)
    (a b : Site → ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (y : Site) (C : ℝ) :
    (∑ i, Positive.values Ω (trial ν r y C) i *
      ∑ j, Positive.values Ω b j * Slab.kernel (N := 2) 0 1 x z L
        (Positive.values Ω a + Positive.values Ω b) i j) =
      C / Report.unit ν r *
        ∑ i ∈ region Ω (move y (box (18*r))), Positive.U (graphWeight x z L) (a+b) b i := by
  rw [region, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Positive.values, trial, clip, Positive.U, K_eq]
  split
  · rfl
  · rw [zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
