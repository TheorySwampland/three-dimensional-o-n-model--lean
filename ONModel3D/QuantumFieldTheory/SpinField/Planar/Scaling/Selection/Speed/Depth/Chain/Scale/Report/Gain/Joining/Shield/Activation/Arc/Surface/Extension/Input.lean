module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Matrix

/-! Use a single radius for the strong sheet, inverse matrix and dimension. The two constants needed for registration depend only on the central values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

def sheetBound (t : Grade.Gain F o) (η : Wide) (y : Table.Map F.Tone) :=
  ‖F.put t.sheet η.width y‖ + 1

def matrixBound (d : (κ → ℝ) →L[ℝ] κ → ℝ) := ‖d‖ + 1

omit [Fintype κ] in
theorem sheetBound_one (t : Grade.Gain F o) (η : Wide) (y : Table.Map F.Tone) :
    1 ≤ sheetBound t η y := le_add_of_nonneg_left (norm_nonneg _)

theorem matrixBound_one (d : (κ → ℝ) →L[ℝ] κ → ℝ) :
    1 ≤ matrixBound d := le_add_of_nonneg_left (norm_nonneg _)

structure Input (t : Grade.Gain F o) (η : Wide) (Y : ℝ → Table.Map F.Tone)
    (D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)) (δ : ℝ → ℝ) (Δ r : ℝ) where
  pos : 0 < r
  U : Flow.Family → Curve r
  V : Module.End (Curve r) (κ → Curve r)
  d : Curve r
  scalar : ∀ w, ∀ x : ℝ, |x| < r → read x (U w) = t.actual η (Y x) w
  paid : ∀ w, ∀ z ∈ domain r, t.a^Grade.total w * ‖point z (U w)‖ ≤
    sheetBound t η (Y 0) * load F.ratio.val F.cost η.val w
  dual : ∀ x : ℝ, |x| < r → change (read x).toRingHom V = (D x).toLinearMap
  entries : ∀ z ∈ domain r, ∀ i j : κ, ‖point z (Book.entry V i j)‖ ≤ matrixBound (D 0)
  real : ∀ x : ℝ, |x| < r → read x d = δ x
  upper : ∀ z ∈ domain r, (point z d).re ≤ Δ + 1

theorem inputs (t : Grade.Gain F o) (η : Wide) (hy : AnalyticAt ℝ Y 0)
    (hd : AnalyticAt ℝ D 0) (ha : AnalyticAt ℝ δ 0) (h₀ : δ 0 = Δ) :
    ∃ r : ℝ, Nonempty (Input t η Y D δ Δ r) := by
  obtain ⟨a,ha,hdim⟩ := dimension ha h₀
  obtain ⟨b,hb,_,_,rfl,hV⟩ := matrix hd
  obtain ⟨c,hc,_,_,rfl,hU⟩ := strong t η hy
  let r := min a (min b c)
  have hr : 0 < r := lt_min ha (lt_min hb hc)
  have hra : r ≤ a := min_le_left ..
  have hrb : r ≤ b := (min_le_right ..).trans (min_le_left ..)
  have hrc : r ≤ c := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨d,hx,hz⟩ := hdim r hr hra
  obtain ⟨V,he,hp⟩ := hV r hr hrb
  choose U hu hw using hU
  refine ⟨r,⟨hr,fun w => narrow hr hrc (U w),V,d,?_,?_,he,hp,hx,hz⟩⟩
  · exact fun w x hx => (narrow_read hr hrc _ hx).trans (hu w x (hx.trans_le hrc))
  intro w z hz
  rw [narrow_point hr hrc _ hz]
  exact hw w z (ball_subset_ball hrc hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
