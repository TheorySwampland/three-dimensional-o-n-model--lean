module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Cap.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Half
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prices in sloped rectangles

Rotating a straight band multiplies both normalized lengths
by the same stretch. In particular, the aspect ratio passed to a
one-sided horizontal test is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Cap

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u a δ m k : ℝ} {g : ℝ → ℝ}

namespace Line

variable (P : Line)

def zone (a : ℝ) := {z | |P.along z| < 6*a/5 ∧ |P.normal z| < 4*a}

def band (a e : ℝ) := P.zone a ∩ {z | |P.along z| < a ∧ |P.normal z| < e}

def lower (a e : ℝ) := (P.zone a ∩ {z | z.im < P.height z.re}) \ P.band a e

def upper (a e : ℝ) := (P.zone a ∩ {z | P.height z.re ≤ z.im}) \ P.band a e

def cost (S : Finset Sweep.Site → ℝ) (a e : ℝ) :=
  price S (P.band a e) (P.lower a e) (P.upper a e)

def target (a e : ℝ) : Frame := ⟨.east,.north,0,0,a*P.stretch,e*P.stretch,0⟩

theorem near_re (z : ℂ) :
    |z.re - P.start| ≤ |P.along z| + |P.slope| * |P.normal z| := by
  rw [P.recover_re z,← abs_mul]
  exact abs_sub ..

theorem near_im (z : ℂ) :
    |z.im - P.intercept| ≤ |P.slope| * |P.along z| + |P.normal z| := by
  rw [P.recover_im z,← abs_mul]
  exact abs_add_le ..

theorem window_zone (a : ℝ) : Sweep.Window (P.zone a) := by
  refine ⟨((isOpen_lt P.continuous_along.abs continuous_const).inter
    (isOpen_lt P.continuous_normal.abs continuous_const)).measurableSet,?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨(6*a/5 + |P.slope| * (4*a) + |P.start|) +
    (|P.slope| * (6*a/5) + 4*a + |P.intercept|),?_⟩
  intro z hz
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · have h := (P.near_re z).trans (add_le_add hz.1.le
      (mul_le_mul_of_nonneg_left hz.2.le (abs_nonneg _)))
    linarith only [h,abs_sub_abs_le_abs_sub z.re P.start]
  have h := (P.near_im z).trans (add_le_add
    (mul_le_mul_of_nonneg_left hz.1.le (abs_nonneg _)) hz.2.le)
  linarith only [h,abs_sub_abs_le_abs_sub z.im P.intercept]

theorem window_band (a e : ℝ) : Sweep.Window (P.band a e) :=
  ⟨(P.window_zone a).measurable.inter ((isOpen_lt P.continuous_along.abs continuous_const).inter
    (isOpen_lt P.continuous_normal.abs continuous_const)).measurableSet,
    (P.window_zone a).bounded.subset inter_subset_left⟩

theorem height_continuous : Continuous (fun z : ℂ => P.height z.re) := by
  unfold height
  fun_prop

theorem window_lower (a e : ℝ) : Sweep.Window (P.lower a e) :=
  Sweep.Window.sdiff ⟨(P.window_zone a).measurable.inter
    (isOpen_lt Complex.continuous_im P.height_continuous).measurableSet,
    (P.window_zone a).bounded.subset inter_subset_left⟩ (P.window_band a e)

theorem window_upper (a e : ℝ) : Sweep.Window (P.upper a e) :=
  Sweep.Window.sdiff ⟨(P.window_zone a).measurable.inter
    (isClosed_le P.height_continuous Complex.continuous_im).measurableSet,
    (P.window_zone a).bounded.subset inter_subset_left⟩ (P.window_band a e)

theorem target_zone (a e : ℝ) (z : ℂ) :
    z ∈ P.zone a ↔ P.place z ∈ (P.target a e).flatZone := by
  simp only [zone,Frame.flatZone,target,Frame.x,Frame.y,Step.along,rise,place,sub_zero,
    mem_ofPred_eq,abs_mul,abs_of_pos P.stretch_pos]
  rw [show 6*(a*P.stretch)/5 = (6*a/5)*P.stretch by ring,← mul_assoc,
    mul_lt_mul_iff_left₀ P.stretch_pos,mul_lt_mul_iff_left₀ P.stretch_pos]

theorem target_band (a e : ℝ) (z : ℂ) :
    z ∈ P.band a e ↔ P.place z ∈ (P.target a e).flatBand := by
  rw [band,Frame.flatBand,mem_inter_iff,mem_inter_iff,P.target_zone a e]
  simp only [target,Frame.x,Frame.y,Step.along,rise,place,sub_zero,mem_ofPred_eq,
    abs_mul,abs_of_pos P.stretch_pos,mul_lt_mul_iff_left₀ P.stretch_pos]

theorem target_cost (ht : TranslationInvariant S) (a e : ℝ) :
    P.cost S a e = (P.target a e).flatReading S := by
  apply rigid_price ht P.rigid (P.window_band ..) (P.window_lower ..) (P.window_upper ..)
    (P.target a e).window_flatBand (P.target a e).window_flatLower (P.target a e).window_flatUpper
  · exact .of_forall (P.target_band a e)
  · refine .of_forall fun z => ?_
    rw [lower,Frame.flatLower,Set.mem_sdiff,Set.mem_sdiff,mem_inter_iff,mem_inter_iff,
      P.target_band,P.target_zone a e]
    change (_ ∧ z.im < P.height z.re) ∧ _ ↔ (_ ∧ P.normal z * P.stretch - 0 < 0) ∧ _
    rw [sub_zero,← not_le,← not_le (b := P.normal z * P.stretch),
      mul_nonneg_iff_of_pos_right P.stretch_pos,← not_lt,← not_lt (b := (0:ℝ)),P.normal_neg]
  refine .of_forall fun z => ?_
  rw [upper,Frame.flatUpper,Set.mem_sdiff,Set.mem_sdiff,mem_inter_iff,mem_inter_iff,
    P.target_band,P.target_zone a e]
  change (_ ∧ P.height z.re ≤ z.im) ∧ _ ↔ (_ ∧ 0 ≤ P.normal z * P.stretch - 0) ∧ _
  rw [sub_zero,mul_nonneg_iff_of_pos_right P.stretch_pos,← not_lt,← not_lt (b := (0:ℝ)),
    P.normal_neg]

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Cap
end
