module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Regular
import Mathlib.MeasureTheory.Integral.Prod

/-! The coefficient of the three-point function has positive bounds at all large radii.
The lower bound is the averaged three-point function of twoplane/regular.md (2), which
converges to the coefficient times a fixed integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Growth (triple)
open Tensor (point corner shell)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The three-point function at points with different coordinates. -/
theorem triple_point (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Regular i j ν)
    (hn : Null i j ν) (he : Expansion i j ν) {u v : Space} (hu : ∀ a : Fin 3, u a ≠ 0)
    (hv : ∀ a : Fin 3, v a ≠ 0) (huv : ∀ a : Fin 3, u a ≠ v a) :
    Tendsto (fun R => read i j ν [.spot true u,.spot true v,.pole false 0] R -
      2 * coefficient i j ν R * (‖u‖⁻¹ * ‖v‖⁻¹)) atTop (𝓝 0) := by
  have hv0 : v ≠ 0 := fun h0 => hv 0 (by simp [h0])
  obtain ⟨K,hK,hc⟩ := contraction_small h hij hr hv0
  obtain ⟨m,hm,hm1,hm2,hm3⟩ : ∃ m : ℝ, 0 < m ∧ (∀ a : Fin 3, m ≤ |u a|) ∧
      (∀ a : Fin 3, m ≤ |v a|) ∧ ∀ a : Fin 3, m ≤ |u a - v a| := by
    have h1 (w : Space) (hw : ∀ a : Fin 3, w a ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ a : Fin 3, m ≤ |w a| :=
      ⟨min |w 0| (min |w 1| |w 2|),lt_min (abs_pos.mpr (hw 0))
        (lt_min (abs_pos.mpr (hw 1)) (abs_pos.mpr (hw 2))),fun a => by fin_cases a <;> simp⟩
    obtain ⟨m₁,h2,h3⟩ := h1 u hu
    obtain ⟨m₂,h4,h5⟩ := h1 v hv
    obtain ⟨m₃,h6,h7⟩ := h1 (u - v) fun a => sub_ne_zero.mpr (huv a)
    exact ⟨min m₁ (min m₂ m₃),by positivity,fun a => (min_le_left _ _).trans (h3 a),
      fun a => ((min_le_right _ _).trans (min_le_left _ _)).trans (h5 a),
      fun a => ((min_le_right _ _).trans (min_le_right _ _)).trans (h7 a)⟩
  let r := m / 5
  have hr0 : 0 < r := by positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (‖u‖ + ‖v‖ + r + 1)
  have hL1 : 1 ≤ L := by
    have : (0:ℝ) < L := lt_of_le_of_lt (by positivity) hL
    exact_mod_cast this
  have hnu := norm_nonneg u
  have hnv := norm_nonneg v
  have hmv : m ≤ ‖v‖ := (hm2 0).trans (Tensor.abs_apply_le v 0)
  rw [Metric.tendsto_nhds]
  intro η hη
  let D := ‖u - v‖⁻¹ * K + 1
  have hD : 0 < D := by positivity
  let δ := min (min (r / 8) (1 / 16)) (min (‖v‖ / 4) (η / (4 * D)))
  have hv1 : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ r / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ ‖v‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ η / (4 * D) := (min_le_right _ _).trans (min_le_right _ _)
  have hr5 : 4 * r < m := by
    simp only [r]
    linarith
  have h1 := he 2 ![v,0] ![.single true,.double false] true u r (δ / 4) δ L (by positivity)
    (by linarith) (by linarith) (by
      intro k l hkl
      have hva : Apart r v 0 := ⟨hv0,fun a => .inr (by
        simpa using hr5.trans_le (hm2 a))⟩
      have hav : Apart r 0 v := ⟨hv0.symm,fun a => .inr (by
        simpa using hr5.trans_le (hm2 a))⟩
      fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | exact hva | exact hav)
    (by
      intro k
      fin_cases k
      · exact ⟨fun h0 => huv 0 (congrArg (fun w : Space => w 0) h0),
          fun a => .inr (hr5.trans_le (hm3 a))⟩
      · exact ⟨fun h0 => hu 0 (congrArg (fun w : Space => w 0) h0),
          fun a => .inr (by simpa using hr5.trans_le (hm1 a))⟩) ⟨0,by
      intro k
      fin_cases k
      · exact hr5.trans_le (hm3 0)
      · simpa using hr5.trans_le (hm1 0)⟩ (by linarith) (by
      intro k
      fin_cases k
      · show ‖v‖ + r < L
        linarith
      · show ‖(0 : Space)‖ + r < L
        rw [norm_zero]
        linarith)
  have h2 := he 1 ![0] ![.residue true false] true v r δ (4 * δ) L hδ le_rfl (by linarith)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (by
      intro k
      fin_cases k
      exact ⟨hv0,fun a => .inr (by simpa using hr5.trans_le (hm2 a))⟩) ⟨0,by
      intro k
      fin_cases k
      simpa using hr5.trans_le (hm2 0)⟩ (by linarith) (by
      intro k
      fin_cases k
      show ‖(0 : Space)‖ + r < L
      rw [norm_zero]
      linarith)
  have hw1 : word L (δ / 4) ![v,0] ![Kind.single true,.double false] =
      [.spot true v,.pole false 0] := by
    simp [word,List.finRange_succ,Kind.pieces]
  have hw2 : word L δ ![(0 : Space)] ![Kind.residue true false] =
      [.well true L δ 0,.pole false 0] := by
    simp [word,List.finRange_succ,Kind.pieces]
  rw [hw1] at h1
  rw [hw2] at h2
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,sub_zero] at h1
  simp only [Fin.sum_univ_one,Matrix.cons_val_zero,sub_zero] at h2
  have h3 := (h2.add ((coefficient_scale hn hδ hδ2 hL1).const_mul ‖v‖⁻¹)).const_mul ‖u‖⁻¹
  simp only [mul_zero,add_zero] at h3
  have h4 := h1.add h3
  rw [add_zero] at h4
  filter_upwards [(Metric.tendsto_nhds.mp h4) (η / 2) (half_pos hη),
    hc δ L hδ (by linarith)] with R h5 h6
  rw [Real.dist_eq,sub_zero] at h5 ⊢
  have hperm : read i j ν [.well true L δ 0,.spot true v,.pole false 0] R =
      read i j ν [.spot true v,.well true L δ 0,.pole false 0] R :=
    read_perm (List.Perm.swap _ _ _)
  rw [hperm] at h5
  set x := read i j ν [.well true L δ v,.spot true v,.pole false 0] R
  have h7 : |‖u - v‖⁻¹ * x| ≤ η / 4 := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    calc ‖u - v‖⁻¹ * |x| ≤ ‖u - v‖⁻¹ * (K * δ) := by gcongr
      _ ≤ D * δ := by
        simp only [D]
        nlinarith
      _ ≤ D * (η / (4 * D)) := by gcongr
      _ = η / 4 := by field_simp
  have h8 := abs_lt.mp h5
  have h9 := abs_le.mp h7
  rw [abs_lt]
  constructor <;> linarith [h8.1,h8.2,h9.1,h9.2]

/-- Almost all pairs of points have different coordinates. -/
theorem ae_generic : ∀ᵐ q : Space × Space ∂(volume : Measure Space).prod volume,
    ∀ a : Fin 3, q.1 a ≠ 0 ∧ q.2 a ≠ 0 ∧ q.1 a ≠ q.2 a := by
  have hz (f : (Space × Space) →L[ℝ] ℝ) (hf : ∃ q, f q ≠ 0) :
      ∀ᵐ q ∂(volume : Measure Space).prod volume, f q ≠ 0 := by
    have h1 : (LinearMap.ker f.toLinearMap) ≠ ⊤ := fun h => by
      obtain ⟨q,hq⟩ := hf
      exact hq (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : q ∈ LinearMap.ker f.toLinearMap))
    have h2 := Measure.addHaar_submodule ((volume : Measure Space).prod volume) _ h1
    exact measure_mono_null (fun q hq => by simpa using hq) h2
  rw [ae_all_iff]
  intro a
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj a
  let e : Space := EuclideanSpace.single a 1
  have he : P e = 1 := by simp [P,e]
  filter_upwards [hz (P.comp (.fst ℝ Space Space)) ⟨(e,0),by simp [he]⟩,
    hz (P.comp (.snd ℝ Space Space)) ⟨(0,e),by simp [he]⟩,
    hz (P.comp (.fst ℝ Space Space) - P.comp (.snd ℝ Space Space)) ⟨(e,0),by simp [he]⟩]
    with q h1 h2 h3
  exact ⟨h1,h2,fun h4 => h3 (sub_eq_zero.mpr h4)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
