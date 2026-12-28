module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Clock

/-! The dyadic reading remains valid at negative powers of two.
The only restriction is that the separating plane follows the first
admissible time of the chosen width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution)
open Selection.Threshold (Fiber)
open Delete.Exterior (PlaneTest)

variable {ι : Type*} {l : Filter ι} {N u : ι → ℕ} {a B : ℝ} {j : ℕ}
  {P : Fiber} {C : ℝ → Frame P l} {x : Resolution P} {D : P.E →L[ℝ] P.E}

theorem Measurements.strong {b : Board l N a} {F : b.Action}
    (h : Measurements C b F x D) (hn : Tendsto N l atTop) (ha : 0 < a)
    (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B) (hf : ∀ᶠ i in l, ‖F i‖ ≤ 1)
    (k : ℕ) (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 (time a k))) :
    Tendsto (fun i => dist (vector b F i (u i))
      ((C (time a k)).lift i (D (x.state (k+3))))) l (𝓝 0) := by
  have hs := vector_stable hn (time_pos ha k) hu (clock_limit hn ha k) hb hf
  have hh := hs.add ((C (time a k)).strong _ (h.norm k) (h.weak k))
  rw [add_zero] at hh
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) hh

theorem integer_time (m : ℤ) (hm : 3 ≤ m+j) :
    time (Axial.width j) ((m+j).toNat-3) = (2:ℝ)^m := by
  rw [time,Axial.width,Nat.sub_add_cancel (by omega),← zpow_natCast,
    Int.toNat_of_nonneg (by omega),zpow_add₀ (by norm_num),zpow_natCast,
    mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

variable {b : Board l N (Axial.width j)} {F : b.Action}
  {K : Board.Patch N (Axial.width j)} {T : ∀ i, Square.Map (size (Axial.width j) (N i))}

theorem Measurements.integer (h : Measurements C b F x D) (hn : Tendsto N l atTop)
    (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B) (hf : ∀ᶠ i in l, ‖F i‖ ≤ 1)
    (m : ℤ) (hm : 3 ≤ m+j) (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^m))) :
    Tendsto (fun i => dist (vector b F i (u i))
      ((C ((2:ℝ)^m)).lift i (D (x.state (m+j).toNat)))) l (𝓝 0) := by
  rw [← integer_time m hm] at hu ⊢
  have ht := h.strong hn (Axial.width_pos j) hb hf _ hu
  rwa [Nat.sub_add_cancel (by omega)] at ht

theorem integer (hr : b.Resolves F x D) (hp : PlaneTest C b F x D) (hf : b.Fitted K T F)
    (m : ℤ) (hm : 3 ≤ m+j) (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^m))) :
    Tendsto (fun i => dist (wave (u i) (read _ (K i)))
      ((C ((2:ℝ)^m)).lift i (D (x.state (m+j).toNat)))) l (𝓝 0) := by
  have hn := stepped (by positivity : 0 < (2:ℝ)^m) hu
  rw [← integer_time m hm] at hu ⊢
  have ht := hp.aligned hf hr hn ((m+j).toNat-3) hu
  rw [Nat.sub_add_cancel (by omega)] at ht
  simpa only [time,Nat.sub_add_cancel (show 3 ≤ (m+j).toNat by omega)] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
