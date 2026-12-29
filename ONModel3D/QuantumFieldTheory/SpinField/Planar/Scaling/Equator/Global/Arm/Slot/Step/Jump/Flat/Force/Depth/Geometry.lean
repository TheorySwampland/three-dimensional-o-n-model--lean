module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Definition
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

def endBlock (r a : ℝ) := {z : ℂ | z.re ∈ Ioc (-r) 0 ∧ z.im ∈ Ico (-a) 0}

def rest (T r a : ℝ) := {z : ℂ | z.re ∈ Ioc (-r) 0 ∧ z.im ∈ Ioo (-T) (-a)}

theorem window_endBlock (r a : ℝ) : Sweep.Window (endBlock r a) := by
  refine ⟨(Complex.measurable_re measurableSet_Ioc).inter
    (Complex.measurable_im measurableSet_Ico),isBounded_iff_forall_norm_le.mpr ⟨r+a,?_⟩⟩
  rintro z ⟨⟨hx,hx'⟩,hy,hy'⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonpos hx']
    exact neg_le.mp hx.le
  rw [abs_of_neg hy']
  exact neg_le.mp hy

theorem window_rest (T r : ℝ) {a : ℝ} (ha : 0 < a) : Sweep.Window (rest T r a) :=
  ⟨(Complex.measurable_re measurableSet_Ioc).inter (Complex.measurable_im measurableSet_Ioo),
    (window_X T r).bounded.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.trans (neg_neg_of_pos ha)⟩)⟩

theorem split {T a : ℝ} (ha : 0 < a) (ht : a < T) (r : ℝ) :
    X T r = endBlock r a ∪ rest T r a := by
  ext z
  simp only [X,endBlock,rest,mem_union,mem_ofPred_eq,mem_Ioc,mem_Ioo,mem_Ico]
  grind

variable {S : Finset Sweep.Site → ℝ}

theorem end_le (hs : Submodular S) (ht : TranslationInvariant S) {R T H L A M : ℝ}
    (hr : 0 < R) (hT : (M+1)*R < T) (hl : R < L)
    (ha : ∀ V : Set ℂ, Sweep.Window V → V ⊆ {z : ℂ | R < z.re ∨ z.im < -(M+1)*R} →
      charge S (square M R) (base M R) V ≤ A) :
    charge S (endBlock R (M*R)) (cutD T L) (cutZ H R L) ≤ A := by
  let V := cutD T L ∩ {z : ℂ | R < z.re ∨ z.im < -(M+1)*R}
  have hv : Sweep.Window V :=
    ⟨(window_cutD T L).measurable.inter
      ((measurableSet_lt measurable_const Complex.measurable_re).union
        (measurableSet_lt Complex.measurable_im measurable_const)),
      (window_cutD T L).bounded.subset inter_subset_left⟩
  have hz := window_cutZ H R L hr
  have h := ha (V ∪ cutZ H R L) (hv.union hz)
    (union_subset inter_subset_right (fun _ hw => .inl hw.1.1))
  have hd : Disjoint (square M R) V := disjoint_left.mpr fun _ hw hw' =>
    hw'.1.1.1.not_gt hw.2.1
  rw [Slot.chain S (window_square M R) (window_base M R) hv hz] at h
  have hq : Front.Rigid (fun z => z) := ⟨0,1,fun z => by simp⟩
  refine le_trans (le_of_eq (rigid_charge ht hq (window_endBlock R (M*R)) (window_cutD T L) hz
    (window_square M R) ((window_base M R).union hv) hz ?_ ?_ (.of_forall fun _ => Iff.rfl)))
    ((le_add_of_nonneg_left (Slot.charge_nonneg (H := base M R) hs (window_square M R) hv hd)).trans h)
  · filter_upwards [avoid_re 0,Front.avoid_im (-(M*R))] with z hx hy
    simp only [endBlock,square,mem_ofPred_eq,mem_Ioc,mem_Ico]
    grind
  have hmt : -T < -(M+1)*R := by rw [neg_mul]; exact neg_lt_neg hT
  filter_upwards [avoid_re 0,avoid_re R,Front.avoid_im (-(M+1)*R),Front.avoid_im 0] with z hx hx' hy hy'
  simp only [V,cutD,D,base,mem_union,mem_inter_iff,mem_ofPred_eq]
  grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth
end
