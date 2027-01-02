module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Diagonal

/-! Identify the derivative and the time response with homogeneous coefficients of the same observed row before returning to unrestricted arguments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Move Secant
open Lag (realResponse scalar_response raw_derivative)
open Network.Flow (Wide)
open scoped Topology

variable {ι κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {α u η γ : Wide} {l : Filter ℕ} {w A : ℕ → ℝ}
    {F : Flow.Frame κ} {r : ℕ} {N : Flow.Tuning κ} {o : F.Tables} {Y : Flow.Family → ℝ}
    {B : F.Solvable ι N r o Y} {d : ℕ → X}
    {Φ : Table.Map F.Tone → (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {V : Family ℕ X (Flow.Column X (ι → ℝ))}
    {H : Family ℕ X (X →L[ℝ] X →L[ℝ] Table.Map F.Tone)}
    {graph : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {p : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone} {N₀ : ℕ → ℕ} {C D : ℝ} {a : Arm.Rate}
    {price₀ : ℕ → F.Tone → ℝ}

local notation "P" => Magnetic.raw (Layer.chart F) z A N₀ p


set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6144 in
theorem uniform (hs : Arm.Stage l F A N₀ graph price₀ a C D)
    (hm : Layer.Matches l (Layer.chart F) A N₀ (Layer.weigh F u.val (Arm.layers graph)) p C)
    (hr : Meet.Weight.Room l w A N₀)
    (data : B.PeriodData) (hΦ : AnalyticAt ℝ Φ (F.slice o α.width))
    (hu : u.val < η.val)
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) P q)
    (he : ∀ n M b : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ t, F.size t ≤ b * window w s →
      |(Layer.load F η.val t)⁻¹ *
          fderiv ℝ (fun a => PowerSeries.coeff (n+1) (graph s (N₀ s) t a)) x y -
        realResponse Φ q data.project V (Table.eval t) s n x y -
        productTerm H v s x n y t| ≤ K * ‖w s^M‖) :
    ∀ n M b : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) t,
      F.size t ≤ b * window w s →
      |(Layer.load F η.val t)⁻¹ *
          fderiv ℝ (fun a => PowerSeries.coeff (n+1) (graph s (N₀ s) t a)) x y -
        realResponse Φ q data.project V (Table.eval t) s n x y -
        productTerm H v s x n y t| ≤ K * ‖w s^M * ‖x‖^n‖ * ‖y‖ := by
  obtain ⟨g,hg⟩ := hΦ
  let Q := Secant.derivative (Move.read (F.widen u.val η.val) P) -
    (atTable g (F.slice o α.width) q ⋄ outer_response data.project V) - Series.apply H v
  intro n M b
  obtain ⟨K,hK,h⟩ := he n M b
  refine ⟨K,hK,?_⟩
  filter_upwards [h,hr.graphs b,raw_derivative hs hm hr hu.le z n,
    scalar_response hg hq.limit data.project V] with s h₀ hf hd ht' x y t hsize
  have heq (x y : X) : Table.eval t (Q s n (fun _ => x) y) =
      (Layer.load F η.val t)⁻¹ *
          fderiv ℝ (fun a => PowerSeries.coeff (n+1) (graph s (N₀ s) t a)) x y -
        realResponse Φ q data.project V (Table.eval t) s n x y -
        productTerm H v s x n y t := by
    rw [← hd t (hsize.trans hf) x y,inv_mul_cancel_left₀ (Layer.load_pos F η.val t).ne',
      ← ht' (Table.eval t) n x y]
    simp only [Q, Pi.sub_apply, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
      Series.apply_diag]
    rfl
  rw [← heq]
  refine diagonal (Table.eval t) (Q s n) ?_ x y
  intro a b ha hb
  rw [heq]
  exact h₀ a b ha hb t hsize

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
