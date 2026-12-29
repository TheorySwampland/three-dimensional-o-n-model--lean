module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product

/-! Keep the spatial trace of a magnetic letter and choose its real time window independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Recovery.Plane (space vacuum)
open scoped ContDiff

structure Slice where
  b : Letter
  temporal : ℝ → ℝ
  smooth : ContDiff ℝ ∞ temporal
  compact : HasCompactSupport temporal

def Letter.asWindow (b : Letter) : Slice :=
  ⟨b,b.temporal,b.temporal_smooth,b.temporal_compact⟩

def Slice.test (w : Slice) : RealTest :=
  Transfer.separatedTest w.smooth w.b.spatial_smooth w.compact w.b.spatial_compact

theorem Slice.test_apply (w : Slice) (x : Point 2) :
    w.test x = w.temporal (x 0) * w.b.spatial (Reading.event x).2 :=
  Transfer.separatedTest_apply _ _ _ _ x

theorem Slice.test_compact (w : Slice) : HasCompactSupport ⇑w.test :=
  Transfer.separatedTest_compact w.smooth w.b.spatial_smooth w.compact w.b.spatial_compact

def Slice.entry (w : Slice) : JointField.Letter 2 (Fin 2) :=
  (w.b.color, JointField.complexify w.test)

@[simp] theorem Letter.asWindow_entry (b : Letter) : b.asWindow.entry = b.entry := rfl

namespace Traces

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Traces hm) {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))

def pulseWindow (w : Slice) {c : ℝ} (hc : 0 < c) : space Q →L[ℂ] space Q :=
  average H w.smooth.continuous w.compact (T.op w.b hc)

theorem pulseWindow_self (w : Slice) {c : ℝ} (hc : 0 < c) :
    IsSelfAdjoint (T.pulseWindow H w hc) :=
  average_self H _ _ (T.op_self w.b hc)

@[simp] theorem pulseWindow_asWindow (b : Letter) {c : ℝ} (hc : 0 < c) :
    T.pulseWindow H b.asWindow hc = T.pulse H b hc := rfl

def productWindow (n : ℕ) (w : List Slice) : space Q →L[ℂ] space Q :=
  (w.map fun b => T.pulseWindow H b (level_pos n)).prod

@[simp] theorem productWindow_asWindow (n : ℕ) (w : List Letter) :
    T.productWindow H n (w.map Letter.asWindow) = T.product H n w := by
  simp only [productWindow, product, List.map_map, Function.comp_def, pulseWindow_asWindow]

theorem productWindow_star (n : ℕ) (w : List Slice) :
    star (T.productWindow H n w) = T.productWindow H n w.reverse := by
  induction w with
  | nil => exact ContinuousLinearMap.adjoint_one
  | cons b w ih =>
    have hs : star (T.productWindow H n (b :: w)) =
        star (T.productWindow H n w) * star (T.pulseWindow H b (level_pos n)) :=
      ContinuousLinearMap.adjoint_comp _ _
    rw [hs, (T.pulseWindow_self H b _).star_eq, ih, List.reverse_cons]
    simp only [productWindow, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]

end Traces
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
