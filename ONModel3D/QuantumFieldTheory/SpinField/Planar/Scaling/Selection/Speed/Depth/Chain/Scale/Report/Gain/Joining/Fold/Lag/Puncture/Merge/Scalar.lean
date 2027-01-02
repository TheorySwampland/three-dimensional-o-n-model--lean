module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Reading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Cancel the measured reference pair without dividing by a perturbed formal series. The remaining charge is linear in the four errors. Average the two directed references only after the separate cancellations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Filter Finset WordJet PowerSeries
open Real (exp)
open scoped Classical Topology

variable {j k P M : ℕ} {α ε H δ E : ℝ}

variable {a b r r' p q u v : Direction}

theorem single (hδ : δ ≤ 1) (hH : 1 ≤ H)
    (ha : testNorm k 1 (a-p) ≤ δ) (hb : testNorm k 1 (b-q) ≤ δ)
    (hu : testNorm k 1 (1-u) ≤ δ) (hr : testNorm k 1 (r-v) ≤ δ)
    (hp : testNorm k 1 p ≤ H) (hq : testNorm k 1 q ≤ H) (hv : testNorm k 1 v ≤ H)
    (he : testNorm k 1 (p*u-q*v) ≤ E) :
    testNorm k 1 (a-b*r) ≤ E + 5*H*δ := by
  have hd : 0 ≤ δ := (apply_nonneg ..).trans ha
  have h₁ : testNorm k 1 (p*(1-u)) ≤ H*δ :=
    (map_mul_le_mul ..).trans (mul_le_mul hp hu (apply_nonneg ..) (zero_le_one.trans hH))
  have h₂ : testNorm k 1 (q*(r-v)) ≤ H*δ :=
    (map_mul_le_mul ..).trans (mul_le_mul hq hr (apply_nonneg ..) (zero_le_one.trans hH))
  have h₃ : testNorm k 1 r ≤ 1+H := by
    have h := (map_add_le_add (testNorm k 1) (r-v) v).trans (add_le_add (hr.trans hδ) hv)
    rwa [sub_add_cancel] at h
  have h₄ : testNorm k 1 ((b-q)*r) ≤ δ*(1+H) :=
    (map_mul_le_mul ..).trans (mul_le_mul hb h₃ (apply_nonneg ..) hd)
  rw [show a-b*r = ((a-p) + p*(1-u) + (p*u-q*v)) - q*(r-v) - (b-q)*r by ring]
  refine (map_sub_le_add ..).trans ((add_le_add ((map_sub_le_add ..).trans
    (add_le_add ((map_add_le_add ..).trans (add_le_add
      ((map_add_le_add ..).trans (add_le_add ha h₁)) he)) h₂)) h₄).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hH hd]

theorem average (h : testNorm k 1 (a-b*r) ≤ E) (h' : testNorm k 1 (a-b*r') ≤ E) :
    testNorm k 1 (a-C (1/2:ℝ)*b*(r+r')) ≤ E := by
  have he : a-C (1/2:ℝ)*b*(r+r') = C (1/2:ℝ)*((a-b*r)+(a-b*r')) := by
    have h₀ : (C (1/2:ℝ) : Direction) + C (1/2:ℝ) = 1 := by
      rw [← map_add,add_halves,map_one]
    have h₁ : a = (C (1/2:ℝ) + C (1/2:ℝ))*a := by rw [h₀,one_mul]
    calc
      _ = (C (1/2:ℝ) + C (1/2:ℝ))*a - C (1/2:ℝ)*b*(r+r') := congrArg (· - _) h₁
      _ = _ := by ring
  rw [he]
  refine (map_mul_le_mul ..).trans ?_
  have h₀ : testNorm k 1 (C (1/2:ℝ)) = 1/2 := by
    rw [testNorm,radius_C,realNorm_eq,abs_of_pos (by norm_num)]
  rw [h₀]
  exact (mul_le_mul_of_nonneg_left ((map_add_le_add ..).trans (add_le_add h h'))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
