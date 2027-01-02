module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Centers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Translate the domain of a calibrated arm provided its terminal clearance fits. The origin is used only to select the common geometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Range

open Critical Filter Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet.Adjust (Geometry)
open scoped Classical

variable {κ A : Type} [Fintype A] {m N j B n i g d : ℕ} {R ρ r : Spacing}
    {F : Flow.Frame κ} {b : Book κ} {K : Channel (width m) A} {ε : ℝ}

variable {p : Site}

theorem offset (h : Layout.Context K N j B n 0 R ρ F b ε r)
    (hp : ‖p‖ + 6*(Layout.level F.ratio r n).val ≤ Layout.size m j) :
    Layout.Context K N j B n p R ρ F b ε r := by
  refine ⟨⟨h.plan.ratio,h.plan.step,fun i hi => ?_⟩,
    h.interior,h.small,h.margin,h.spread,h.left,h.right⟩
  have z := h.plan.zone i hi
  refine ⟨z.base,z.exponent,z.large,z.small,z.sensor,z.short,z.lower,?_⟩
  have hr : 1 ≤ F.ratio.val := by linarith only [h.plan.large]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hi) r.property.le)
    (by norm_num : (0:ℝ) ≤ 6))).trans hp

def Available (K : Channel (width m) A) (N j B : ℕ) (R ρ : Spacing)
    (F : Flow.Frame κ) (b : Book κ) (ε : ℝ) :=
  ∀ {n : ℕ} {r : Spacing} {p : Site}, (j:ℝ)^(4*N+8) ≤ r.val →
    (Layout.level F.ratio r n).val ≤ (width m:ℝ)^j →
    ‖p‖ + 6*(Layout.level F.ratio r n).val ≤ Layout.size m j →
    Layout.Context K N j B n p R ρ F b ε r

theorem available [Fintype κ] (h : Geometry F b m g N B R ρ ε)
    (hc : Meet.Mixing.Interior K) (hR : R.val ≤ 1/4096) (hρ : 64*ρ.val ≤ ε) :
    ∀ᶠ j : ℕ in atTop, Available K N j B R ρ F b ε := by
  have hh := Layout.context h.level h.width_eq hc h.short h.protect
    (h.large.trans_eq h.ratio.symm) h.ratio h.room hR h.inner h.sensor h.margin hρ 1
  filter_upwards [hh] with j hj n r p hr hv hp
  exact offset (hj 0 (by simp) n r hr (by rwa [one_mul])) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Range
end
