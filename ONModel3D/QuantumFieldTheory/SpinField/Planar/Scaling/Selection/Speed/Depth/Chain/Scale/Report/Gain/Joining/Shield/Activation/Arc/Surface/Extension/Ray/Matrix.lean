module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Ray.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Input

/-! Uniform dual entries and a one-unit bound on the real part of the
magnetic dimension on the same family of rays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

namespace Ray

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem dimension {δ : U → ℝ} {Δ : ℝ}
    (h : AnalyticAt ℝ δ 0) (h₀ : δ 0 = Δ) :
    ∃ r > (0:ℝ), ∀ v : U, ‖v‖ ≤ 1 → ∃ d : Curve r,
      (∀ x : ℝ, |x| < r → read x d = δ (x • v)) ∧
      ∀ z ∈ domain r, (point z d).re ≤ Δ + 1 := by
  obtain ⟨r,hr,hq⟩ := readings h
  refine ⟨r,hr,fun v hv => ?_⟩
  obtain ⟨q,he,_,hd⟩ := hq v hv (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨q,he,fun z hz => ?_⟩
  have hh := (Complex.re_le_norm _).trans (hd z hz)
  rw [ContinuousLinearMap.id_apply,h₀,Complex.sub_re,Complex.ofReal_re,
    ContinuousLinearMap.norm_id] at hh
  exact (sub_le_iff_le_add'.mp hh)

open Network.Flow.Mark Matrix
open Scaling.Selection.Letter.Period.Magnetic.Print (change change_entry entries_apply)

variable {κ : Type} [Fintype κ] {D : U → ((κ → ℝ) →L[ℝ] κ → ℝ)}


theorem matrix (h : AnalyticAt ℝ D 0) :
    ∃ r > (0:ℝ), ∀ v : U, ‖v‖ ≤ 1 → ∀ s > (0:ℝ), s ≤ r →
      ∃ V : Module.End (Curve s) (κ → Curve s),
        (∀ x : ℝ, |x| < s → change (read x).toRingHom V = (D (x • v)).toLinearMap) ∧
        ∀ z ∈ domain s, ∀ i j : κ, ‖point z (Book.entry V i j)‖ ≤ matrixBound (D 0) := by
  obtain ⟨r,hr,hq⟩ := readings h
  refine ⟨r,hr,fun v hv s hs hsr => ?_⟩
  choose f hf hb _ using fun i j : κ => hq v hv (coordinate i j)
  have hC := matrixBound_one (D 0)
  let V := (Matrix.of fun i j => narrow hs hsr (f i j)).mulVecLin
  have he (i j : κ) : Book.entry V i j = narrow hs hsr (f i j) := by
    dsimp only [V]
    rw [Book.entry,mulVecLin_apply,mulVec_single_one]
    rfl
  refine ⟨V,fun x hx => ?_,fun z hz i j => ?_⟩
  · have ht : Book.entry (change (read x).toRingHom V) = Book.entry (D (x • v)).toLinearMap := by
      funext i j
      rw [change_entry,he]
      exact (narrow_read hs hsr _ hx).trans (hf i j x (hx.trans_le hsr))
    apply LinearMap.ext
    intro y
    rw [← entries_apply,← entries_apply (D (x • v)).toLinearMap,ht]
  rw [he,narrow_point hs hsr _ hz]
  exact (hb i j z (ball_subset_ball hsr hz)).trans
    (mul_le_of_le_one_left (zero_le_one.trans hC) (coordinate_le i j))

end Ray

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
