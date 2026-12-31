module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula

/-! Read the short-period endpoint pairing in the stationary algebra
and keep the local left inverse on a neighborhood of the actual law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Filter
open Slot (put_analytic sampled_entry)
open Mark (gram panel Trace Bridge)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} (o : F.Tables) (u : Wide)

def pairing (x : Table.Map F.Tone) : (κ → ℝ) →L[ℝ] κ → ℝ :=
  matrix ((F.pairing o).sampled u (F.put o u.width x))

theorem pairing_analytic : AnalyticAt ℝ (pairing o u) (F.slice o u.width) :=
  (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Table.Map (κ × κ))
    (F := (κ → ℝ) →L[ℝ] κ → ℝ) matrix _).comp (((F.pairing o).analytic_sampled u).comp_of_eq
    (put_analytic o u _) (F.put_slice o u.width))

variable [Fintype ι] {J : Type} [CommRing J] [Algebra ℝ J] (t : Trace ι J)
    {x : (ι → ℝ) → Table.Map F.Tone} {N : Tuning κ}
    {L : Mark.Space J →ₗ[J] J} {D : Module.End J (κ → J)} {hd : ∀ y, gram F L (D y) = y}

theorem pairing_read (hp : F.Paid N F.bound) (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = F.slice o u.width) (hb : Bridge F L (panel F L D hd) (t.diagram o u x)) :
    t.matrix (pairing o u ∘ x) = gram F L := by
  refine Mark.vector_ext fun j => funext fun i => ?_
  rw [t.matrix_single]
  have ht := hx.continuousAt.tendsto
  rw [hx₀] at ht
  refine (t.congr (g := fun z => ∑ q : Fin F.ends.count × Fin F.ends.count,
    F.ends.left i q.1 * F.ends.right j q.2 * Mark.datum o u x (F.bridge q.1 q.2 0) z) ?_).trans ?_
  · filter_upwards [ht.eventually (sampled_entry u (F.pairing o) rfl)] with z hz
    rw [Function.comp_apply,← entry_apply,pairing,entry_matrix]
    exact (hz (i,j)).trans (Frame.pairing_form hp o _ i j)
  exact (t.weighted_diagram o u hx (fun q : Fin F.ends.count × Fin F.ends.count =>
    F.ends.left i q.1 * F.ends.right j q.2) (fun q => F.bridge q.1 q.2 0)).trans
      (Bridge.entry F L hb i j 0).symm

variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r : ℕ} {V : Family → ℝ}
    {o} (s : F.Solvable ι N r o V)

theorem dual_near : ∀ᶠ y in 𝓝 (F.slice o u.width),
    (dual s u y).comp (pairing o u y) = 1 := by
  have he : IsUnit (pairing o u (F.slice o u.width)) := by
    rw [pairing,F.put_slice,(F.pairing o).sampled_base rfl s.steady]
    exact s.pairing
  filter_upwards [(pairing_analytic o u).continuousAt.eventually (Units.isOpen.mem_nhds he),
    sampled_entry u s.twin rfl,sampled_entry u (F.pairing o) rfl] with y hy hd hp
  have hj : dual s u y = (pairing o u y)⁻¹ʳ := by
    have hg : pairing o u y = matrix (bounded ((F.pairing o).form
        (value F.cost F.period_pos (F.put o u.width y) u.width))) := by
      refine matrix_ext fun i j => ?_
      rw [pairing,entry_matrix,entry_matrix,bounded_finite]
      exact hp (i,j)
    refine matrix_ext fun i j => ?_
    rw [dual,entry_matrix,hg]
    exact (hd (i,j)).trans (Symbol.inverse_form (F.pairing o) rfl s.steady s.pairing _ i j)
  rw [hj]
  exact Ring.inverse_mul_cancel _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
