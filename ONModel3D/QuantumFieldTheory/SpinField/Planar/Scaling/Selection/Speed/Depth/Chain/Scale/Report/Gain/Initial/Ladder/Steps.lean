module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Separation
import Mathlib.Tactic.Linarith

/-! Separation for reports whose levels vary from cell to cell inside
the box, as long as each level is close to one homogeneous level that
passes the local estimate. The levels outside the box are arbitrary. In
particular any set of cells may already show the next level. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open scoped Classical

theorem steps {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ d C a : ℝ, 0 < δ ∧ 0 < d ∧ 0 < C ∧ 0 < a ∧
    ∀ {W B : Type} [Fintype W] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      {c : Site} {L m n N : ℕ} (Q : Sensor W c L) (μ : Level W B) (κ : Site → Level W B)
      (h : box n ⊆ box N), m+16 ≤ n → (through Q fun _ => μ).Small n (domain n) δ →
      (∀ i ∈ box n, ∀ w, ∑ b, |(κ i).prob w b - μ.prob w b| ≤ d) →
      ∀ (F : Table W B N → ℝ) (H : Word B n → Table W B N → ℝ), (∀ z, |F z| ≤ 1) →
        ReadsOn (fun i : ↥(box N) => i.val ∈ (box m : Set Site)) F → (∀ η z, |H η z| ≤ 1) →
        (∀ η, ReadsOn (fun i : ↥(box N) => ¬ i.val ∈ (domain n : Set Site)) (H η)) →
        |∑ z, joint Q κ ν z * ((F z - guess Q κ ν F (report h z)) * H (report h z) z)| ≤
          C * (1+(n:ℝ))^2 * Real.exp (-(a*((n:ℝ)-m))) := by
  obtain ⟨δ,C,a,hδ,hC,ha,hs⟩ := separation hν
  obtain ⟨d,hd,hc⟩ := Sensor.stable hδ
  refine ⟨δ/2,d,C,a,half_pos hδ,hd,hC,ha,?_⟩
  intro W B _ _ _ _ c L m n N Q μ κ h hmn hμ hκ F H hF hFm hH hHo
  refine hs Q κ h hmn (hc (fun v hv i hi => ?_) hμ) F H hF hFm hH hHo
  have hin : i ∈ box n := by
    rw [Critical.mem_box_norm]
    have h₁ := (Critical.mem_box_norm (x := v) (r := n-4)).mp hv
    have h₂ := (Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box v i 3).mp hi
    have h₃ : ((n-4 : ℕ):ℝ) = (n:ℝ)-4 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have h₄ := norm_add_le (i-v) v
    rw [sub_add_cancel] at h₄
    rw [h₃] at h₁
    norm_num at h₂
    linarith only [h₁,h₂,h₄]
  refine (integral_mono (((through Q κ).distance_test (through Q fun _ => μ) i).integrable _)
    (integrable_const d) fun σ => through_distance Q (hκ i hin) σ).trans_eq ?_
  simp only [integral_const,probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
