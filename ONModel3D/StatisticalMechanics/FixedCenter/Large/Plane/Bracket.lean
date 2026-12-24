module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Linearity and order of the conditional expectation over the angles of a
hidden plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {σ : I → Spin N} {F G : (I → Circle) → ℝ}

omit [Fintype I] in
theorem continuous_re (i : I) : Continuous (fun x : I → Circle => XY.re (x i)) :=
  XY.continuous_re.comp (continuous_apply i)

omit [Fintype I] in
theorem continuous_im (i : I) : Continuous (fun x : I → Circle => XY.im (x i)) :=
  XY.continuous_im.comp (continuous_apply i)

omit [Fintype I] in
theorem continuous_re_mul (i j : I) : Continuous (fun x : I → Circle => XY.re (x i * x j)) :=
  XY.continuous_re.comp ((continuous_apply i).mul (continuous_apply j))

omit [Fintype I] in
private theorem comp (hF : Continuous F) : Continuous (fun η : I → Spin 2 => F (XY.points I η)) :=
  hF.comp (XY.points I).continuous

theorem bracket_add (hF : Continuous F) (hG : Continuous G) :
    bracket a b u v J h σ (fun x => F x + G x) =
      bracket a b u v J h σ F + bracket a b u v J h σ G := by
  simp only [bracket_eq_mean]
  exact LayerBridge.Capacity.mean_add _ (comp hF) (comp hG) (continuous_rotorAction _ _ _ _)

theorem bracket_sub (hF : Continuous F) (hG : Continuous G) :
    bracket a b u v J h σ (fun x => F x - G x) =
      bracket a b u v J h σ F - bracket a b u v J h σ G := by
  simp only [bracket_eq_mean]
  exact LayerBridge.Capacity.mean_sub _ (comp hF) (comp hG) (continuous_rotorAction _ _ _ _)

theorem bracket_const_mul (F : (I → Circle) → ℝ) (r : ℝ) :
    bracket a b u v J h σ (fun x => r * F x) = r * bracket a b u v J h σ F := by
  simp only [bracket_eq_mean]
  exact LayerBridge.Capacity.mean_const_mul _ _ r

theorem bracket_const (r : ℝ) : bracket a b u v J h σ (fun _ => r) = r := by
  rw [bracket_eq_mean]
  exact LayerBridge.Capacity.mean_const (continuous_rotorAction _ _ _ _) r

theorem bracket_mono (hF : Continuous F) (hG : Continuous G) (hle : ∀ x, F x ≤ G x) :
    bracket a b u v J h σ F ≤ bracket a b u v J h σ G := by
  simp only [bracket_eq_mean]
  exact LayerBridge.Capacity.mean_mono (continuous_rotorAction _ _ _ _) (comp hF) (comp hG)
    fun η => hle _

theorem abs_bracket_le (hF : Continuous F) {r : ℝ} (hle : ∀ x, |F x| ≤ r) :
    |bracket a b u v J h σ F| ≤ r := by
  rw [bracket_eq_mean]
  exact LayerBridge.Capacity.abs_mean_le (continuous_rotorAction _ _ _ _) (comp hF) fun η => hle _

theorem bracket_sum {T : Type*} (S : Finset T) {F : T → (I → Circle) → ℝ}
    (hF : ∀ t, Continuous (F t)) :
    bracket a b u v J h σ (fun x => ∑ t ∈ S, F t x) =
      ∑ t ∈ S, bracket a b u v J h σ (F t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bracket_const 0
  | @insert t S ht ih =>
    simp only [Finset.sum_insert ht]
    rw [bracket_add (hF t) (continuous_finsetSum _ fun t _ => hF t), ih]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
