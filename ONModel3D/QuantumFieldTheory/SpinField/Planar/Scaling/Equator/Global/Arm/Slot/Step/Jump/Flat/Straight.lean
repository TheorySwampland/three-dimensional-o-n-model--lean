module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Definition

/-! # A straight test above the horizontal axis

The band includes the zero level. Its lower buffer is the
strict lower half of the containing rectangle. Its upper buffer
contains every remaining point in the upper half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

def bar (R e : ℝ) : Set ℂ := {z | |z.re| < R ∧ 0 ≤ z.im ∧ z.im < e}

def room (W H : ℝ) : Set ℂ := {z | |z.re| < W ∧ |z.im| < H}

def bottom (W H : ℝ) := room W H ∩ {z | z.im < 0}

def top (W H : ℝ) := room W H ∩ {z | 0 ≤ z.im}

def one (S : Finset Sweep.Site → ℝ) (W H R e : ℝ) :=
  price S (bar R e) (bottom W H) (top W H \ bar R e)

theorem window_room (W H : ℝ) : Sweep.Window (room W H) := by
  refine ⟨((isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)).measurableSet,?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨W + H,?_⟩
  intro z hz
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1.le hz.2.le)

theorem window_bar (R e : ℝ) : Sweep.Window (bar R e) := by
  refine ⟨((isOpen_lt Complex.continuous_re.abs continuous_const).measurableSet.inter
    ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
      (isOpen_lt Complex.continuous_im continuous_const).measurableSet)),?_⟩
  refine (window_room R e).bounded.subset ?_
  rintro z ⟨hx,h₁,h₂⟩
  exact ⟨hx,by rwa [abs_of_nonneg h₁]⟩

theorem window_bottom (W H : ℝ) : Sweep.Window (bottom W H) :=
  ⟨(window_room ..).measurable.inter
    (isOpen_lt Complex.continuous_im continuous_const).measurableSet,
    (window_room ..).bounded.subset inter_subset_left⟩

theorem window_top (W H : ℝ) : Sweep.Window (top W H) :=
  ⟨(window_room ..).measurable.inter
    (isClosed_le continuous_const Complex.continuous_im).measurableSet,
    (window_room ..).bounded.subset inter_subset_left⟩

theorem one_mono (hs : Submodular S) {W H W' H' : ℝ} (hw : W ≤ W') (hh : H ≤ H')
    (R e : ℝ) : one S W' H' R e ≤ one S W H R e := by
  have hr : room W H ⊆ room W' H' :=
    fun _ h => ⟨h.1.trans_le hw,h.2.trans_le hh⟩
  exact add_le_add
    (forward hs (window_bar ..) (window_bottom ..) (window_bottom ..)
      (fun _ h => ⟨hr h.1,h.2⟩)
      (disjoint_left.mpr fun z hu hv => (show 0 ≤ z.im from hu.2.1).not_gt hv.2))
    (forward hs (window_bar ..) ((window_top ..).sdiff (window_bar ..))
      ((window_top ..).sdiff (window_bar ..))
      (fun _ h => ⟨⟨hr h.1.1,h.1.2⟩,h.2⟩)
      (disjoint_left.mpr fun _ hu hv => hv.2 hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
