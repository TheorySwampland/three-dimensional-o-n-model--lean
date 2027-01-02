module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Distance
import Mathlib.Tactic.Linarith

/-! There is enough room between the shifted observation sites
to control both annular reports separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene loc unit Allowed Apart)
open TreeJet.Layout (point diameter Placed)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {m j : ℕ} {ε : ℝ}
    {t : F.Tone} {u v : Cut.Atom (Contact.form t)} {p q : Signal.Mark} {ρ : Spacing}

theorem width_le (hp : Nearby (point b t j u) p)
    (hu : Allowed u) (hb : b.unit.val ≤ 1) (ρ : Spacing) :
    (Signal.step F j).val * diameter ρ p ≤ ρ.val * unit F.ratio.val (scene t) u := by
  rw [hp.diameter]
  exact (Layout.sensor_width b j ρ hu).trans (mul_le_mul_of_nonneg_left
    (Short.comparison b.unit hb F.ratio.property (scene t) u).2 ρ.property.le)

theorem gap (hp : Nearby (point b t j u) p) (hq : Nearby (point b t j v) q)
    (hu : Allowed u) (hv : Allowed v) (ha : Apart F.ratio.val ε (scene t) u v)
    (hb : b.unit.val ≤ 1) (hρ : 2*ρ.val ≤ ε)
    (h : Placed m 1 j (diameter ρ p) p.1) (h' : Placed m 1 j (diameter ρ q) q.1) :
    ((diameter ρ p:ℝ) + diameter ρ q)/2 < ‖p.1-q.1‖ := by
  have hn := mul_le_mul_of_nonneg_right hρ (add_nonneg
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) u).le
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) v).le)
  have hd : 0 < (Signal.step F j).val := (Signal.step F j).property
  have h₁ : (64:ℝ) ≤ diameter ρ p := by exact_mod_cast h.room.minimum
  have h₂ : (64:ℝ) ≤ diameter ρ q := by exact_mod_cast h'.room.minimum
  apply (mul_lt_mul_iff_right₀ hd).mp
  linarith only [distance hp hq hu hv ha,hn,width_le hp hu hb ρ,width_le hq hv hb ρ,hd,
    mul_le_mul_of_nonneg_left h₁ hd.le,mul_le_mul_of_nonneg_left h₂ hd.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
