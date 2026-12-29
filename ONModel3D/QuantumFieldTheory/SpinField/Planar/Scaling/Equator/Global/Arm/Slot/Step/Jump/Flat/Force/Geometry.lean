module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Boundary
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

def cutD (T L : ℝ) := D T ∩ {z : ℂ | z.re < L}

def cutZ (H R L : ℝ) := Z H R ∩ {z : ℂ | z.re < L}

def tip (R : ℝ) := {z : ℂ | z.re ∈ Ioc (-R) 0 ∧ z.im ∈ Ico (-R) 0}

def stem (T R : ℝ) := {z : ℂ | z.re ∈ Ioc (-R) 0 ∧ z.im ∈ Ioo (-T) (-R)}

theorem window_cutD (T L : ℝ) : Sweep.Window (cutD T L) := by
  refine ⟨(measurable_D T).inter (measurableSet_lt Complex.measurable_re measurable_const),
    isBounded_iff_forall_norm_le.mpr ⟨L + T,?_⟩⟩
  rintro z ⟨⟨hx,hy,hy'⟩,hx'⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
    ((abs_of_pos hx).le.trans hx'.le) ((abs_of_neg hy').le.trans (neg_le.mp hy.le)))

theorem window_cutZ (H R L : ℝ) (hr : 0 < R) : Sweep.Window (cutZ H R L) := by
  refine ⟨(measurable_Z H R).inter (measurableSet_lt Complex.measurable_re measurable_const),
    isBounded_iff_forall_norm_le.mpr ⟨L + H,?_⟩⟩
  rintro z ⟨⟨hx,hy,hy'⟩,hx'⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
    ((abs_of_pos (hr.trans hx)).le.trans hx'.le) ((abs_of_pos hy).le.trans hy'.le))

theorem window_tip (R : ℝ) : Sweep.Window (tip R) := by
  refine ⟨(Complex.measurable_re measurableSet_Ioc).inter
    (Complex.measurable_im measurableSet_Ico),isBounded_iff_forall_norm_le.mpr ⟨R + R,?_⟩⟩
  rintro z ⟨⟨hx,hx'⟩,hy,hy'⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonpos hx']
    exact neg_le.mp hx.le
  rw [abs_of_neg hy']
  exact neg_le.mp hy

theorem window_stem (T R : ℝ) : Sweep.Window (stem T R) :=
  ⟨(Complex.measurable_re measurableSet_Ioc).inter (Complex.measurable_im measurableSet_Ioo),
    (window_X T R).bounded.subset (by
      intro z hz
      exact ⟨hz.1,hz.2.1,hz.2.2.trans (by linarith only [hz.1.1,hz.1.2])⟩)⟩

theorem split_X {T R : ℝ} (hr : 0 < R) (ht : 2*R < T) : X T R = tip R ∪ stem T R := by
  ext z
  simp only [X,tip,stem,mem_union,mem_ofPred_eq,mem_Ioc,mem_Ioo,mem_Ico]
  grind

variable {S : Finset Sweep.Site → ℝ} {q : ℂ → ℂ} {A B C A' B' C' : Set ℂ}

theorem rigid_charge (ht : TranslationInvariant S) (h : Front.Rigid q)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hc : Sweep.Window C)
    (ha' : Sweep.Window A') (hb' : Sweep.Window B') (hc' : Sweep.Window C')
    (ea : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ A ↔ q z ∈ A')
    (eb : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ B ↔ q z ∈ B')
    (ec : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ C ↔ q z ∈ C') :
    charge S A B C = charge S A' B' C' := by
  have eab : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ A ∪ B ↔ q z ∈ A' ∪ B' :=
    (ea.and eb).mono fun _ hz => or_congr hz.1 hz.2
  have ebc : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ B ∪ C ↔ q z ∈ B' ∪ C' :=
    (eb.and ec).mono fun _ hz => or_congr hz.1 hz.2
  have eabc : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ A ∪ B ∪ C ↔ q z ∈ A' ∪ B' ∪ C' :=
    (eab.and ec).mono fun _ hz => or_congr hz.1 hz.2
  rw [Slot.charge_eq S ha hb hc,Slot.charge_eq S ha' hb' hc',
    h.average ht (ha'.union hb') (ha.union hb) eab,h.average ht (hb'.union hc') (hb.union hc) ebc,
    h.average ht hb' hb eb,h.average ht ((ha'.union hb').union hc') ((ha.union hb).union hc) eabc]

theorem avoid_re (c : ℝ) : ∀ᵐ z ∂(volume : Measure ℂ), z.re ≠ c := by
  have hp : QuasiMeasurePreserving Complex.re volume volume :=
    Measure.quasiMeasurePreserving_fst.comp
      Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
    rw [ae_iff]
    simp
  exact hp.ae h

theorem tip_le (hs : Submodular S) (ht : TranslationInvariant S) {R T H L A : ℝ}
    (hr : 0 < R) (hT : 2*R < T) (hl : R < L)
    (ha : ∀ V : Set ℂ, Sweep.Window V → V ⊆ {z : ℂ | R < z.re ∨ z.im < -2*R} →
      charge S (Opening.square R) (Opening.base R) V ≤ A) :
    charge S (tip R) (cutD T L) (cutZ H R L) ≤ A := by
  let V := cutD T L ∩ {z : ℂ | R < z.re ∨ z.im < -2*R}
  have hv : Sweep.Window V :=
    ⟨(window_cutD T L).measurable.inter
      ((measurableSet_lt measurable_const Complex.measurable_re).union
        (measurableSet_lt Complex.measurable_im measurable_const)),
      (window_cutD T L).bounded.subset inter_subset_left⟩
  have hz := window_cutZ H R L hr
  have h := ha (V ∪ cutZ H R L) (hv.union hz)
    (union_subset inter_subset_right (fun _ hw => .inl hw.1.1))
  have hd : Disjoint (Opening.square R) V := disjoint_left.mpr fun _ hw hw' =>
    hw'.1.1.1.not_gt hw.2.1
  rw [Slot.chain S (Opening.window_square R) (Opening.window_base R) hv hz] at h
  have hq : Front.Rigid (fun z => z) := ⟨0,1,fun z => by simp⟩
  refine le_trans (le_of_eq (rigid_charge ht hq (window_tip R) (window_cutD T L) hz
    (Opening.window_square R) ((Opening.window_base R).union hv) hz ?_ ?_ (.of_forall fun _ => Iff.rfl)))
    ((le_add_of_nonneg_left (Slot.charge_nonneg (H := Opening.base R) hs (Opening.window_square R) hv hd)).trans h)
  · filter_upwards [avoid_re 0,Front.avoid_im (-R)] with z hx hy
    simp only [tip,Opening.square,mem_ofPred_eq,mem_Ioc,mem_Ico]
    grind
  filter_upwards [avoid_re 0,avoid_re R,Front.avoid_im (-2*R),Front.avoid_im 0] with z hx hx' hy hy'
  simp only [V,cutD,D,Opening.base,mem_union,mem_inter_iff,mem_ofPred_eq]
  grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force
end
