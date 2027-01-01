module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ideal

/-! Read the Taylor identity at the stronger output width, using just the
finite logarithmic window of the original graph. The multiplier is retained
when the full table is restricted to the final width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Move Secant
open Network.Flow (Wide)
open scoped Topology

variable {ι κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {α u η γ : Wide} {l : Filter ℕ} {w A : ℕ → ℝ}
    {F : Flow.Frame κ} {r : ℕ} {N : Flow.Tuning κ} {o : F.Tables} {Y : Flow.Family → ℝ}
    {B : F.Solvable ι N r o Y} {δ θ : ℝ} {d : ℕ → X}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {V : Family ℕ X (Flow.Column X (ι → ℝ))}
    {H : Family ℕ X (X →L[ℝ] X →L[ℝ] Table.Map F.Tone)}
    {graph : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {p : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone} {N₀ : ℕ → ℕ} {C D : ℝ} {a : Arm.Rate}
    {price : ℕ → F.Tone → ℝ}

local notation "P" => Magnetic.raw (Layer.chart F) z A N₀ p

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6144 in
theorem control (data : B.PeriodData) (hδ : Time.Margin F δ)
    (ha : α.val + δ * Tree.scope F < u.val) (ht : θ ∈ Set.Ioo (Time.discount F δ) 1)
    (hu : u.val < η.val) (hη : η.val < γ.val)
    (hw : PositiveScale l w) (hP : BoundedCoeff l P)
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) P q)
    (hV : BoundedCoeff l V) (hv : BoundedCoeff l v) (hH : BoundedCoeff l H)
    (hs : Arm.Stage l F A N₀ graph price a C D)
    (hm : Layer.Matches l (Layer.chart F) A N₀ (Layer.weigh F u.val (Arm.layers graph)) p C)
    (hr : Meet.Weight.Room l w A N₀)
    (he : ∀ n M b : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) t,
      F.size t ≤ b * window w s →
      |(Layer.load F η.val t)⁻¹ *
          fderiv ℝ (fun a => PowerSeries.coeff (n+1) (graph s (N₀ s) t a)) x y -
        realResponse (Time.moving B hδ ha θ η) q data.project V (Table.eval t) s n x y -
        productTerm H v s x n y t| ≤ K * ‖w s^M * ‖x‖^n‖ * ‖y‖) :
    ∀ t, HasFPowerSeriesAt (Time.moving B hδ ha θ γ) t (F.slice o α.width) →
      Modulo l w v (derivative (Move.read (F.widen u.val γ.val) P))
        (atTable t (F.slice o α.width) q ⋄ outer_response data.project V) := by
  obtain ⟨g,hg⟩ := Time.moving_analytic data hδ ha hu ht
  have hR : BoundedCoeff l (outer_response data.project V) :=
    chain_bounded (bounded_constant _) hV
  have h₁ := (Evaluates.field hg hq.bounded hq.limit hw.zero).bounded
  have hc : OnGraphs l w F
      (derivative (Move.read (F.widen u.val η.val) P) -
       (atTable g (F.slice o α.width) q ⋄ outer_response data.project V) - Series.apply H v) := by
    intro n M b
    obtain ⟨K,hK,h⟩ := he n M b
    refine ⟨K,hK,?_⟩
    filter_upwards [h,hr.graphs b,raw_derivative hs hm hr hu.le z n,
      scalar_response hg hq.limit data.project V] with s h₀ hf hd ht' x y t hsize
    have ht'' := ht' (Table.eval t) n x y
    have hL := (Layer.load_pos F η.val t).ne'
    have hi := h₀ x y t hsize
    rw [← hd t (hsize.trans hf) x y,inv_mul_cancel_left₀ hL,← ht''] at hi
    simp only [Pi.sub_apply,FormalMultilinearSeries.sub_apply,_root_.sub_apply,
      Series.apply_diag]
    exact hi
  intro t ht'
  exact ((derivative_width P hu.le hη.le).modulo v).trans
    ((hc.modulo hw hη (bounded_deriv (bounded_linear _ hP))
      (chain_bounded h₁ hR) hH hv).trans
      ((moving_close B hδ ha hu hη.le hw hq.bounded hq.limit hR hg ht').modulo v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
