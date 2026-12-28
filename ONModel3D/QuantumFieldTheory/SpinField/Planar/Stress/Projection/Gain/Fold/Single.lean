module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Numeric

/-!
# A single pair of magnetic windows at the selected enlargement
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Displacement.Posterior (Source normMoment)
open Displacement.Report (wall)
open Mesh.Grid (centered)

variable {a b z e : ℕ} {p q K B C E A D T η : ℝ}

def height (z r : ℕ) := 2 * Posterior.reach (z*(3*r))

theorem height_lower (hz : 0 < z) (r : ℕ) : 3*r ≤ height z r := by
  have h := (Nat.le_mul_of_pos_left (3*r) hz).trans (Posterior.reach_le _)
  unfold height
  omega

theorem height_output (z r : ℕ) : height z r + 16 * height z r = output z * r := by
  unfold height output dilation Posterior.reach
  ring

def Predicted (p K D T : ℝ) (z r : ℕ) :=
  ∀ X : Observable, Source p K (3*r) X →
    normMoment (height z r) 6 (wall (height z r) X) ≤ D * (T * (1/(z:ℝ))^p)^6

theorem single (hν : IsFreeBoundaryState betaChi ν)
    (hC : Posterior.Costs e C E) (h : Costs ν n (3*r) p K B)
    (hpost : Predicted p K D T z r)
    (hp : 0 < p) (hq : q ≤ 1+p) (hB : 0 < B) (hD : 0 < D) (hT : 0 < T)
    (hz : 0 < z) (hr : 1 ≤ r) (he : e ≤ r) (hs : 8 * (output z * r) ≤ s)
    (hA : 0 ≤ A) (hcost : motion p B (fee n 1) z ≤ A*η) (hpay : penalty p q C D T z ≤ η)
    (hh : Earlier ν A q r r s (.axial 0)) (ha : a ≤ n) (hb : b ≤ n) :
    mirror ν (skew (pair ν (3*r) (3*r) (2*a) (2*b))) s ≤
      bound A q r s η + bound A q r s η := by
  let t := height z r
  let l := 16*t
  have h₀ : 3*r ≤ t := height_lower hz r
  have hR : t+l = output z * r := height_output _ _
  have h₁ := h.source 0 a ha
  have h₂ := h.source 1 b hb
  have hx := h₁.toLocal.mono h₀
  have hy := h₂.toLocal.mono h₀

  have ht : 0 < t := by omega
  have hl : 8*t < l := by unfold l; omega
  have hterm := terminal hν hC (by omega : e ≤ t)
    (by omega : r < t+l) (by omega : t+l < s)
    (neg_offset_mem l) (offset_mem l) (separation hl)
    hx hy ((window_internal ν (3*r) a 0).center ν) ((window_internal ν (3*r) b 1).center ν)
    hD (by positivity : 0 < T * (1/(z:ℝ))^p) (hpost _ h₁) (hpost _ h₂) hh
  rw [hR] at hterm
  refine (loss hν h hp hB (by omega)
    (by omega : 2*(3*r) ≤ l) (by omega : 3*r+l ≤ output z * r) hs ha hb).trans ?_
  exact add_le_add (hterm.trans (terminal_price hA hpay))
    (motion_price hp hq hB (fee_pos _ _).le hr (by omega) (by omega) hcost)

theorem both_le (hν : IsFreeBoundaryState betaChi ν) (hs : 3*r+3*r ≤ s)
    (a b : ℕ) :
    mirror ν (both ν (3*r) (3*r) (2*a) (2*b)) s ≤
      mirror ν (skew (pair ν (3*r) (3*r) (2*a) (2*b))) s +
      mirror ν (skew (pair ν (3*r) (3*r) (2*b) (2*a))) s := by
  rw [both_eq]
  exact add_le hν (local_box (local_skew ((pair_local ..).mono hs)) ν)
    (local_box (local_skew ((pair_local ..).mono hs)) ν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
