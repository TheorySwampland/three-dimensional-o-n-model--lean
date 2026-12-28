module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth.Rectangle
import Mathlib.Tactic.Linarith

/-! # Uniform price of extending the lower buffer

Reduce a possibly irregular conditioning set to the full
rectangle below the band. Adding any deeper rectangular piece
costs a single thin-wing estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R t u q L : ℝ} {F : Frame}

variable {X H K Y A : Set ℂ}

theorem compare (hs : Submodular S) (hx : Sweep.Window X) (hh : Sweep.Window H)
    (hk : Sweep.Window K) (hy : Sweep.Window Y) (ha : Sweep.Window A)
    (h₁ : K ⊆ H) (h₂ : X ∪ H ⊆ A) (hd : Disjoint A Y) :
    charge S X H Y ≤ charge S A K Y := by
  have h₃ := chain_left S hh hx hk hy
  rw [union_eq_right.mpr h₁] at h₃
  have h₄ := charge_nonneg (H := K) hs hh hy
    (hd.mono_left (subset_union_right.trans h₂))
  have h₅ := Apron.enlarge hs (hh.union hx) ha hk hy (by rw [union_comm]; exact h₂) hd
  exact le_trans (le_add_of_nonneg_left h₄) (h₃.symm.le.trans h₅)

def core (F : Frame) := span F (-(8*F.R)) (-(6*F.e))

def range (F : Frame) := span F (-(8*F.R)) (6*F.e)

def extra (F : Frame) (t : ℝ) := span F (-t) (-(6*F.e)) \ core F

theorem extra_window (F : Frame) (t : ℝ) : Sweep.Window (extra F t) :=
  (span_window ..).sdiff (span_window ..)

theorem disjoint_extra (F : Frame) (t : ℝ) : Disjoint (range F) (extra F t) := by
  refine disjoint_left.mpr fun z hz he => ?_
  exact he.2 ⟨hz.1,hz.2.1,he.1.2.2⟩

theorem extra_bound (hs : StripEntropy S b) (hr : 0 < F.R) (he : 0 < F.e)
    (hu : F.e ≤ F.R/8) (ht : 8*F.R ≤ t) :
    charge S (range F) (core F) (extra F t) ≤
      12*F.e/F.R * excess S (2*F.R) (16*F.R) := by
  have h₁ : core F ⊆ range F := by
    rintro z ⟨hx,hy,hz⟩
    exact ⟨hx,hy,by linarith only [he,hz]⟩
  have h₂ : core F ∪ extra F t = span F (-t) (-(6*F.e)) := by
    have hh : core F ⊆ span F (-t) (-(6*F.e)) :=
      fun _ h => ⟨h.1,lt_of_le_of_lt (neg_le_neg ht) h.2.1,h.2.2⟩
    unfold extra
    grind
  have h₃ : range F ∪ extra F t = span F (-t) (6*F.e) := by
    ext z
    simp only [range,extra,core,span,mem_ofPred_eq,Set.mem_sdiff,Set.mem_union]
    grind
  rw [charge_eq S (show Sweep.Window (range F) from span_window ..)
    (show Sweep.Window (core F) from span_window ..) (extra_window ..),
    union_eq_left.mpr h₁,h₂,h₃,core,range]
  simp only [span_average hs.translate]
  have hw := wing hs hr (show 0 < 2*F.R by positivity)
    (l := 8*F.R-6*F.e) (u := 12*F.e) (v := t-8*F.R)
    (by linarith only [hr,hu]) (by linarith only [hr,he]) (by positivity) (sub_nonneg.mpr ht)
  rw [Inner.Polygon.stripWing,
    show 2*(2*F.R) = 4*F.R by ring,
    show 8*F.R-6*F.e+12*F.e = 6*F.e - -(8*F.R) by ring,
    show 8*F.R-6*F.e+(t-8*F.R) = -(6*F.e) - -t by ring,
    show 8*(2*F.R) = 16*F.R by ring] at hw
  convert hw using 4 <;> ring

theorem single (hs : StripEntropy S b) (hr : 0 < F.R) (he : 0 < F.e)
    (hu : F.e ≤ F.R/8) (ht : 8*F.R ≤ t)
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hc : core F ⊆ H)
    (ha : X ∪ H ⊆ range F) :
    charge S X H (extra F t) ≤
      12*F.e/F.R * excess S (2*F.R) (16*F.R) :=
  (compare hs.submod hx hh (span_window ..) (extra_window ..) (span_window ..)
    hc ha (disjoint_extra F t)).trans (extra_bound hs hr he hu ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth
end
