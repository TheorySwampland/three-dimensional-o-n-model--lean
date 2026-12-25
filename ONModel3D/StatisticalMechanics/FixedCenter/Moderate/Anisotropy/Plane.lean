module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Joint
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Attach
import ONModel3D.StatisticalMechanics.ExternalField.Decay.Domination
import Mathlib.Tactic.Linarith

/-! Given the Gaussian variables the action has linear fields in one plane, and
every other axis is free of fields, critical-state/work/moderate.md, section
three, item 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open ExternalField.Decay (graphAction covariance_le_pair pair)

variable {N : ℕ+} {T : Type} {a b c : Fin N}

/-- The two coordinates of the pendants in the plane of `a` and `b`. -/
def axes (a b : Fin N) : T ⊕ T → (Vertex T → Spin N) → ℝ :=
  Sum.elim (fun x σ => (σ (.inr x)).val a) fun x σ => (σ (.inr x)).val b


theorem continuous_axes (a b : Fin N) (i : T ⊕ T) : Continuous (axes a b i) := by
  cases i with
  | inl x => exact (continuous_value a).comp (continuous_apply (Sum.inr x))
  | inr x => exact (continuous_value b).comp (continuous_apply (Sum.inr x))

theorem abs_axes_le (a b : Fin N) (i : T ⊕ T) (σ : Vertex T → Spin N) : |axes a b i σ| ≤ 1 := by
  cases i with
  | inl x => exact abs_value_le _ _
  | inr x => exact abs_value_le _ _

variable [Fintype T] [AddCommGroup T] (β : ℝ) (p : Site →+ T) (s h : ℝ)

/-- The one-site term of a pendant given the Gaussian variables. -/
def drive (a b : Fin N) (g : T ⊕ T → ℝ) (x : T) (t : Spin N) : ℝ :=
  h * t.val a + Real.sqrt (2 * s) * (g (.inl x) * t.val a + g (.inr x) * t.val b)

omit [Fintype T] [AddCommGroup T] in
theorem continuous_drive (g : T ⊕ T → ℝ) (x : T) : Continuous (drive s h a b g x) :=
  ((continuous_value a).const_mul h).add
    ((((continuous_value a).const_mul _).add ((continuous_value b).const_mul _)).const_mul _)

theorem lift_eq (g : T ⊕ T → ℝ) :
    lift (pendantAction (N := N) β p a b 0 h) (axes a b) s g =
      attach (Large.action β p) (drive s h a b g) := by
  funext σ
  simp only [lift, pendantAction_eq, attach, drive, axes, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

theorem lump_eq : lump (pendantAction (N := N) β p a b 0 h) (axes a b) s =
    pendantAction β p a b s h := by
  funext σ
  simp only [lump, pendantAction, planar, axes, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib]
  ring

/-- Given the Gaussian variables, the variance of a coordinate in the plane is at most the
second moment of a coordinate outside. -/
theorem mean_lift_difference_le (hβ : 0 ≤ β) (hca : c ≠ a) (hcb : c ≠ b)
    (g : T ⊕ T → ℝ) (x : T) :
    mean (lift (pendantAction (N := N) β p a b 0 h) (axes a b) s g)
        (fun σ => (σ (.inr x)).val b ^ 2 - (σ (.inr x)).val c ^ 2) ≤
      mean (lift (pendantAction (N := N) β p a b 0 h) (axes a b) s g)
        (fun σ => (σ (.inr x)).val b) ^ 2 := by
  classical
  let w : Vertex T → Fin N → ℝ := Sum.elim (fun _ _ => 0) fun x j =>
    (if j = a then h + Real.sqrt (2 * s) * g (.inl x) else 0) +
      if j = b then Real.sqrt (2 * s) * g (.inr x) else 0
  have he : lift (pendantAction (N := N) β p a b 0 h) (axes a b) s g =
      graphAction source (sink p) (strength β) w fun _ _ => 0 := by
    funext σ
    rw [lift_eq, attach, graphAction, exchange_eq]
    simp only [Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr, zero_mul, sub_zero,
      Finset.sum_const_zero, zero_add, add_mul, ite_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, drive, add_assoc]
    refine congrArg _ (congrArg _ ?_)
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hJ (e : Bond T) : 0 ≤ strength β e := by
    cases e with
    | inl e => exact hβ
    | inr e => exact zero_le_one
  have hw (i : Vertex T) : w i c = 0 := by
    cases i with
    | inl x => rfl
    | inr x => simp [w, hca, hcb]
  have h1 := covariance_le_pair (u := source) (v := sink p) (J := strength β) (w := w)
    (A := fun _ _ => 0) hJ hw (fun _ _ => le_rfl) (fun _ => rfl) hcb hcb (.inr x) (.inr x)
  rw [pair, ← he] at h1
  have h2 := (abs_le.mp h1).2
  rw [covariance] at h2
  simp only [← sq] at h2
  have hc (j : Fin N) : Continuous fun σ : Vertex T → Spin N => (σ (.inr x)).val j ^ 2 :=
    ((continuous_value j).comp (continuous_apply (Sum.inr x))).pow 2
  rw [LayerBridge.Capacity.mean_sub _ (hc b) (hc c) (continuous_lift
    (continuous_pendantAction β p a b 0 h) (continuous_axes a b) g)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
