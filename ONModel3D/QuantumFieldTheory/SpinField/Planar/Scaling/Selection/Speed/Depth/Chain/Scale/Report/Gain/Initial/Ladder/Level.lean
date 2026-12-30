module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reports of a hidden word of each cell by private channels which may
depend on the cell. If two channels differ by a small total variation,
every arrangement of the two over the cells keeps the local estimate of
the homogeneous report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Recovery.Letter (Sensor)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

local notation "Ω" => SpinConfiguration 2

/-- A private channel. Some words may exclude some outputs, but every
output has a word that allows it. -/
structure Level (W B : Type) [Fintype W] [Fintype B] where
  prob : W → B → ℝ
  nonneg : ∀ w b, 0 ≤ prob w b
  total : ∀ w, ∑ b, prob w b = 1
  reached : ∀ b, ∃ w, 0 < prob w b

variable {W B : Type} [Fintype W] [Fintype B] {c : Site} {L n : ℕ}

/-- The report of the hidden words. -/
def through (Q : Sensor W c L) (κ : Site → Level W B) : Sensor B c L where
  read σ i := {
    mass := fun b => ∑ w, (Q.read σ i).mass w * (κ i).prob w b
    positive := fun b => by
      obtain ⟨w,hw⟩ := (κ i).reached b
      exact Finset.sum_pos' (fun w _ => mul_nonneg ((Q.read σ i).positive w).le ((κ i).nonneg w b))
        ⟨w,Finset.mem_univ w,mul_pos ((Q.read σ i).positive w) hw⟩
    total := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,(κ i).total,mul_one,(Q.read σ i).total] }
  measurable i b := Finset.measurable_sum _ fun w _ => (Q.measurable i w).mul_const _
  support i b := fun σ τ h => Finset.sum_congr rfl fun w _ =>
    congrArg (· * (κ i).prob w b) (Q.support i w h)

theorem through_distance (Q : Sensor W c L) {κ μ : Site → Level W B} {d : ℝ} {i : Site}
    (h : ∀ w, ∑ b, |(κ i).prob w b - (μ i).prob w b| ≤ d) (σ : Ω) :
    (through Q κ).distance (through Q μ) i σ ≤ d := by
  have h₁ (b : B) : |∑ w, (Q.read σ i).mass w * (κ i).prob w b -
      ∑ w, (Q.read σ i).mass w * (μ i).prob w b| ≤
        ∑ w, (Q.read σ i).mass w * |(κ i).prob w b - (μ i).prob w b| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_pos ((Q.read σ i).positive w)]
  refine (Finset.sum_le_sum fun b _ => h₁ b).trans ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w)
    ((Q.read σ i).positive w).le).trans_eq ?_
  rw [← Finset.sum_mul,(Q.read σ i).total,one_mul]

/-- The second level on T, the first level elsewhere. -/
def mixed (κ μ : Level W B) (T : Set Site) (i : Site) : Level W B := if i ∈ T then μ else κ

theorem mixed_close (Q : Sensor W c L) {κ μ : Level W B} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ w, ∑ b, |μ.prob w b - κ.prob w b| ≤ d) (T : Set Site) (V : Finset Site) :
    (through Q (mixed κ μ T)).Close (through Q fun _ => κ) V d := by
  intro v _ i _
  have hb (σ : Ω) : (through Q (mixed κ μ T)).distance (through Q fun _ => κ) i σ ≤ d := by
    refine through_distance Q (fun w => ?_) σ
    unfold mixed
    split_ifs
    · exact h w
    · simpa only [sub_self,abs_zero,Finset.sum_const_zero] using hd
  refine (integral_mono (((through Q (mixed κ μ T)).distance_test
    (through Q fun _ => κ) i).integrable _) (integrable_const d) hb).trans_eq ?_
  simp only [integral_const,probReal_univ,one_smul]

/-- One local estimate for every arrangement of two nearby levels. -/
theorem mixed_small {ε : ℝ} (hε : 0 < ε) : ∃ d > (0:ℝ), ∀ {W B : Type} [Fintype W] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {c : Site} {L n : ℕ} {V : Finset Site}
    (Q : Sensor W c L) (κ μ : Level W B),
    (∀ w, ∑ b, |μ.prob w b - κ.prob w b| ≤ d) → (through Q fun _ => κ).Small n V (ε/2) →
    ∀ T : Set Site, (through Q (mixed κ μ T)).Small n V ε := by
  obtain ⟨d,hd,h⟩ := Recovery.Letter.Sensor.stable hε
  exact ⟨d,hd,fun Q κ μ hκ hs T => h (mixed_close Q hd.le hκ T _) hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
