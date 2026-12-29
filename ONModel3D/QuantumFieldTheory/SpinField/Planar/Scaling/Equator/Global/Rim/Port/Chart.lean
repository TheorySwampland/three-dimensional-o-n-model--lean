module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Definition

/-! A tilted square and its two buffers. Only the part of the upper
buffer strictly above the interface is used as a condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace Chart

variable {S : Finset Sweep.Site → ℝ} {φ : ℂ → ℂ} {r h : ℝ}

def lip (φ : ℂ → ℂ) (r h : ℝ) : Set ℂ := φ ⁻¹' Flat.bar (r/8) h

def low (φ : ℂ → ℂ) (r : ℝ) : Set ℂ := φ ⁻¹' Flat.bottom r r

def high (φ : ℂ → ℂ) (r h : ℝ) : Set ℂ :=
  φ ⁻¹' ((Flat.top r r \ Flat.bar (r/8) h) ∩ {z | 0 < z.im})

theorem rigid {e : ℂ} (hu : ‖e‖ = 1) (p : ℂ) : Front.Rigid (fun z => (z-p)*e) := by
  let c : Circle := ⟨e,by
    change e ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,hu]⟩
  refine ⟨-(p*e),c,fun z => ?_⟩
  dsimp only
  rw [rotation_apply,show (c : ℂ) = e from rfl,sub_mul,mul_comm z,sub_eq_neg_add]

theorem window_lip (hp : Front.Rigid φ) (r h : ℝ) : Sweep.Window (lip φ r h) :=
  Move.preimage_window hp (Flat.window_bar ..)

theorem window_low (hp : Front.Rigid φ) (r : ℝ) : Sweep.Window (low φ r) :=
  Move.preimage_window hp (Flat.window_bottom ..)

theorem window_high (hp : Front.Rigid φ) (r h : ℝ) : Sweep.Window (high φ r h) := by
  apply Move.preimage_window hp
  have hw := (Flat.window_top r r).sdiff (Flat.window_bar (r/8) h)
  exact ⟨hw.measurable.inter (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
    hw.bounded.subset inter_subset_left⟩

theorem lip_high (φ : ℂ → ℂ) (r h : ℝ) : Disjoint (lip φ r h) (high φ r h) :=
  disjoint_left.mpr fun _ hz hs => hs.1.2 hz

theorem lip_low (φ : ℂ → ℂ) (r h : ℝ) : Disjoint (lip φ r h) (low φ r) :=
  disjoint_left.mpr fun _ hz hs => hz.2.1.not_gt hs.2

theorem high_low (φ : ℂ → ℂ) (r h : ℝ) : Disjoint (high φ r h) (low φ r) :=
  disjoint_left.mpr fun z hz hs => (show 0 < (φ z).im from hz.2).not_gt hs.2

theorem close {z : ℂ} (hh : h ≤ r) (hz : z ∈ lip φ r h ∪ high φ r h ∪ low φ r) :
    ‖φ z‖ < 2*r := by
  have ha : φ z ∈ Flat.room r r := by
    rcases hz with (hz|hz)|hz
    · change φ z ∈ Flat.bar (r/8) h at hz
      exact ⟨by linarith only [hz.1,abs_nonneg (φ z).re],
        by rw [abs_of_nonneg hz.2.1]; exact hz.2.2.trans_le hh⟩
    · exact hz.1.1.1
    · exact hz.1
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (add_lt_add ha.1 ha.2)

theorem price (ht : TranslationInvariant S) (hp : Front.Rigid φ) (r h : ℝ) :
    Arm.Buffer.price S (lip φ r h) (high φ r h) (low φ r) = G S r (r/8) h := by
  rw [Arm.Buffer.price,add_comm]
  have ha := (Flat.window_top r r).sdiff (Flat.window_bar (r/8) h)
  have hb : Sweep.Window ((Flat.top r r \ Flat.bar (r/8) h) ∩ {z | 0 < z.im}) :=
    ⟨ha.measurable.inter (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
      ha.bounded.subset inter_subset_left⟩
  refine (Flat.rigid_price ht hp (window_lip hp r h) (window_low hp r)
    (window_high hp r h) (Flat.window_bar ..) (Flat.window_bottom ..) hb
    (.of_forall fun _ => Iff.rfl) (.of_forall fun _ => Iff.rfl)
    (.of_forall fun _ => Iff.rfl)).trans ?_
  refine Flat.rigid_price ht Move.rigid_id (Flat.window_bar ..) (Flat.window_bottom ..) hb
    (Flat.window_bar ..) (Flat.window_bottom ..) ha
    (.of_forall fun _ => Iff.rfl) (.of_forall fun _ => Iff.rfl) ?_
  filter_upwards [Front.avoid_im 0] with z hz
  exact ⟨fun h => h.1,fun h => ⟨h,lt_of_le_of_ne h.1.2 (Ne.symm hz)⟩⟩

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
