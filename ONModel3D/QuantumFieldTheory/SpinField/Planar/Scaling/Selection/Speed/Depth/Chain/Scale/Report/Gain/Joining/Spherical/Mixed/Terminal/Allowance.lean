module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Portal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Check the two pole-distance bounds at every possible cut. Both
the native and the rounded sphere use the same original reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

variable {g : Graph} {S : ℝ} {y₀ : Item}

variable {j : Fin g.word.1} {d s : ℝ}

theorem Portal.edge (hp : Portal F g z w q n j d K s)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hi : i ≤ n) :
    Edge z w (Book.sphere F.ratio q i) ∧
    Edge w z (Book.sphere F.ratio (pitch F (move z w q)) i) := by
  have hf := Graph.final_pos (g := g) F.ratio_ge j
  have hb := mul_le_mul_of_nonneg_right hp.safe hf.le
  have h₀ := SpanAt.before F q i
  have hh := mul_le_mul_of_nonneg_left (h₀.high hi) (Atlas.unit_pos q.1).le
  rw [mul_left_comm,← hp.last] at hh
  have ht : 32*(Atlas.unit q.1 * (Book.sphere F.ratio q i).2.val) ≤
      d/2*g.finalScale F.ratio.val j := by linarith only [hh,hb,mul_pos F.period_pos hf]
  have hl := hp.left
  have hr := hp.right
  rw [hp.point] at hl hr
  have hd : d/2*g.finalScale F.ratio.val j ≤ d*g.finalScale F.ratio.val j := by
    linarith only [hb,mul_pos F.period_pos hf]
  have he : Edge z w (Book.sphere F.ratio q i) :=
    ⟨ht.trans (hd.trans hl),ht.trans hr⟩
  have hq : q.1 ∈ Atlas.openDomain z w := he.domain hz (.center _)
  let y := move z w q
  have hy : Atlas.unit y.1 * y.2.val = Atlas.unit q.1*q.2.val := by
    change Atlas.unit (change z w q.1) *
      (Atlas.unit q.1 / Atlas.unit (change z w q.1) * q.2.val) = _
    have ha := Atlas.unit_pos (change z w q.1)
    field_simp
  have hs := mul_le_mul_of_nonneg_left ((Bracket.after F y i).high hi) (Atlas.unit_pos y.1).le
  rw [mul_left_comm,← mul_assoc (Atlas.unit y.1),hy,mul_assoc (Atlas.unit q.1),← hp.last] at hs
  have h₁ : 32*(Atlas.unit y.1*(Book.sphere F.ratio (pitch F y) i).2.val) ≤
      d/2*g.finalScale F.ratio.val j := by linarith only [hs,hb,mul_pos F.period_pos hf]
  have ha : Atlas.chart w y.1 = Atlas.chart z q.1 := Atlas.chart_change hz hw hq
  rw [← ha] at hl hr
  exact ⟨he,h₁.trans hr,h₁.trans (hd.trans hl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! The local reserve pays every interior radius admitted by the
two printed positions. Select one scale for the charge before taking
the sum over markings. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

variable {g : Graph} {S : ℝ} {y₀ : Item}

variable {j : Fin g.word.1} {d s : ℝ}

theorem Portal.sizes (hp : Portal F g z w q n j d K s) (hu : SpanAt F q u i)
    (hi : i ≤ n) (hk : 1 ≤ K) :
    u.2.val ≤ 1 ∧ 27*u.2.val ≤ d*g.finalScale F.ratio.val j ∧ K*(18*u.2.val) ≤ s := by
  have hf := Graph.final_pos (g := g) F.ratio_ge j
  have ht := mul_le_mul_of_nonneg_right hp.safe hf.le
  have hv := hp.native hu hi
  have hh : 27*u.2.val ≤ d*g.finalScale F.ratio.val j := by
    linarith only [hv,ht,mul_pos F.period_pos hf]
  exact ⟨by linarith only [hh,hp.small],hh,
    (mul_le_mul_of_nonneg_left (by linarith only [hv] :
      18*u.2.val ≤ 36*F.period*g.finalScale F.ratio.val j) (zero_le_one.trans hk)).trans hp.room⟩

theorem Portal.gap (hp : Portal F g z w q n j d K s) (hu : SpanAt F q u i)
    (hi : i ≤ n) (h : Fit F) (hk : 1 ≤ K) (hz : ‖z‖ = 1)
    (hv : All (InteriorAt F g z K u) v) :
    gaps v.2 (breadth F.ratio.val v.2) ≤ inflation K * part g s (region g d F.ratio.val j) := by
  obtain ⟨hs,hd,hs'⟩ := hp.sizes hu hi hk
  refine interior_gap h hk hz ?_ ?_ hs hd hs' hv
  · rw [hu.center,hp.point]
  rw [hu.center]
  exact hp.bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
