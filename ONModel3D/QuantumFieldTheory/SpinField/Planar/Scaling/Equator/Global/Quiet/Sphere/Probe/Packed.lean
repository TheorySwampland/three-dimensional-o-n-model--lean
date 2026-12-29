module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Packing
import Mathlib.Tactic.Ring

/-! A polynomial truncation for positive sources, uniform over the
unobserved exterior. Translate the measured configuration many times,
lower every background to one common inner field, and enlarge every
exterior term to a common outer field. One hard annulus then pays for
all the translates together. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Packing
open Collision (Window State)
open NonGaussian (betaChi)

theorem packed_response :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2},
      IsFreeBoundaryState betaChi ν → IsRawField S → p ≠ 0 → Q ∈ clusterLaws ν S p →
      ∀ {a b f : RealTest} {n : ℕ} {c : ℝ}, Window a → Window b → Window f →
      0 < n → 0 ≤ c → (∀ x, ‖x‖ ≤ 18*n → c ≤ a x) → (∀ x, ‖x‖ ≤ 88*n → b x = 0) →
      (∀ x, f x ≤ 1) → (∀ x, 2 < ‖x‖ → f x = 0) →
      (n:ℝ)^3 * c * transverse (Rigid.normalizedLaw Q) (a+b) f b ≤ C := by
  obtain ⟨C,hC,h⟩ := hard_annulus
  refine ⟨C,hC,?_⟩
  intro ν S p Q hν hS hp hQ a b f n c ha hb hf hn hc hs ho hl hi
  let M := Rigid.normalizedLaw Q
  let A := c • pile n f
  let B := pile n b
  have hA : Window A := smul_window hc (pile_window n hf)
  have hB : Window B := pile_window n hb
  have hr := cluster_regular hν hS hp hQ
  have hd : transverse M (A+B) A B ≤ C := by
    refine h hν hS hp hQ hA hB (D := 10*n) (by positivity) ?_ (outer ho)
    intro x hx
    change c * pile n f x = 0
    rw [inside hn hi x hx,mul_zero]
  have he (i : Label n) :
      transverse M (a+b) f b ≤ transverse M (A+B) (shifted (center i) f) B := by
    rw [shifted_arrival hν hS hp hQ (center i)]
    exact arrival_compare hν hS hp hQ (shifted_window _ ha) (shifted_window _ hb)
      (shifted_window _ hf) hA hB (below hn hc ha hs hl hi i) (pile_lower hb i)
  have ht : (n:ℝ)^3 * transverse M (a+b) f b ≤ transverse M (A+B) (pile n f) B := by
    rw [pile,transverse_sum hr (sum_window hA hB)]
    have hi' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Label,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow] using hi'
  have hu : transverse M (A+B) A B = c * transverse M (A+B) (pile n f) B := by
    refine (transverse_comm ..).trans ?_
    rw [show A = c • pile n f from rfl,transverse_smul,transverse_comm M _ B _]
  refine le_trans ?_ hd
  rw [hu,mul_comm ((n:ℝ)^3),mul_assoc]
  exact mul_le_mul_of_nonneg_left ht hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
