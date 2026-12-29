module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Defect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single terminal report experiment suffices for the local
log-weight formula. The larger exterior used to exhibit the energy
may be arbitrarily far away. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory NonGaussian Reference
open Critical.Cut (box_subset)
open Meet.Reading (project positive)
open Meet.Taylor (loss loss_nonneg table)
open Real (log exp)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open scoped Classical

theorem local_weight {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ κ : ℝ, ∀ hκ : 0 < κ, ∀ k : ℕ, 0 < k → ∀ a : ℕ,
    ∀ D > (0:ℝ), ∀ r > (0:ℝ), ∃ B > (0:ℝ), ∃ b : ℕ, ∃ M > (0:ℝ), ∃ d > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (hp : Lower p κ) {o : Site} {L m n N : ℕ} (P : Sensor A o L)
      (_ : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v) (_ : 3*m ≤ 2*n) (hn : n ≤ N)
      (F : Word A n → ℝ) (G : (↥(box N \ box m) → A) → ℝ),
      P.Small n (domain n) δ →
      (table p (positive hp hκ) (box n)).mean (fun y => |F y|^(2*k)) ≤ D*(1+(n:ℝ))^a →
      (table p (positive hp hκ) (box N)).mean (fun x =>
        |log (entries p (box N) x) - F (project (box_subset hn) x) -
          G (project sdiff_subset x)|^k) ≤ D*exp (-(r*n)) →
      (table p (positive hp hκ) (box n \ box m)).mean
        (fun z => |boundary p (box n) (box m) F z|^(2*k)) ≤ B*(1+(n:ℝ))^b ∧
      (table p (positive hp hκ) (box n)).mean (fun y =>
        |log (entries p (box n) y) - F y -
          boundary p (box n) (box m) F (project sdiff_subset y)|^k) ≤ M*exp (-(d*n)) := by
  obtain ⟨δ,C,c,hδ,hC,hc,hu⟩ := physical_discrepancy hν Current.bounded_twist
  refine ⟨δ,hδ,?_⟩
  intro κ hκ k hk a D hD r hr
  obtain ⟨B,hDB,b,hpoly⟩ := remainder_cost hκ hD a (2*k)
  have hB := hD.trans_le hDB
  obtain ⟨M,hM,d,hd,hcut⟩ := clip_rate k b hk hC (show 0 < c/3 by positivity) hB hr
  refine ⟨B,hB,b,M,hM,d,hd,?_⟩
  intro A _ _ _ p hp o L m n N P ha hmn hn F G hs hF hG
  have hm : m ≤ n := by omega
  obtain ⟨h₁,h₂⟩ := hpoly hp hm F hF
  refine ⟨(boundary_moment (positive hp hκ) (box n) (box m) (show 0 < 2*k by omega) F).trans h₁,?_⟩
  obtain ⟨T,hT,_,hcost⟩ := hcut 0 n (by omega)
  have h₃ := hu P ha hm hn hs
  have hsep : (3:ℝ)*m ≤ 2*n := by exact_mod_cast hmn
  have hh : -(c*((n:ℝ)-m)) ≤ -((c/3)*((n:ℝ)-(↑(0:ℕ)))) := by
    rw [Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_left hsep hc.le]
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by positivity))
  have h₄ := hG.trans (mul_le_mul_of_nonneg_right hDB (Real.exp_nonneg _))
  refine (reconstruct hκ hp (box_subset hn) (box_subset hm) hk hT F G).trans
    (hcost ?_ ?_ (loss_nonneg ..) ?_ h₁ h₄ h₂ h₅)
  · exact (table p (positive hp hκ) (box n)).mean_nonneg fun y => pow_nonneg (abs_nonneg _) _
  · exact (table p (positive hp hκ) (box N)).mean_nonneg fun x => pow_nonneg (abs_nonneg _) _
  · exact sum_nonneg fun _ _ => abs_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
