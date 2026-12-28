module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Curve

/-!
# Differentiation through a fixed lattice cell

The moving center is incorporated into the smooth profile. The domain
of integration and the finite set of sampled sites remain fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation


open Critical NonGaussian Filter Posterior Response.Cell
open scoped ContDiff Topology

variable {F : Domain → ℝ}

private theorem cell_derivative (h : ContDiff ℝ ∞ F) (x : Point 2 → Point 2)
    (hx : Continuous x) (t : ℝ) :
    HasDerivAt (fun s => ∫ p in cube, F (s,x p)) (∫ p in cube, time F (t,x p)) t := by
  let A (s : ℝ) (p : Point 2) := F (s,x p)
  let B (s : ℝ) (p : Point 2) := time F (s,x p)
  have ha (s) : Continuous (A s) := h.continuous.comp (continuous_const.prodMk hx)
  have hb : Continuous (Function.uncurry B) :=
    (smooth_time h).continuous.comp (continuous_fst.prodMk (hx.comp continuous_snd))
  have hc := (isCompact_Icc (a := t - 1) (b := t + 1)).prod compact_cube
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hb.continuousOn
  have ht : Continuous (B t) := hb.comp (continuous_const.prodMk continuous_id)

  have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict cube) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact_cube.measure_lt_top⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict cube)
    (F := A) (F' := B) (x₀ := t) (s := Set.Icc (t - 1) (t + 1)) (bound := fun _ => C)
    (Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _))
    (.of_forall fun r => (ha r).aestronglyMeasurable)
    ((ha t).continuousOn.integrableOn_compact compact_cube) ht.aestronglyMeasurable ?_
    (integrable_const _) (.of_forall fun p s _ => has_time h s (x p))).2
  filter_upwards [ae_restrict_mem compact_cube.measurableSet] with p hp s hs
  exact hC (s,p) ⟨hs,hp⟩

variable (ν : Grid.Law) (r : ℕ) (k ℓ u : ℝ) (o : Point 2) (i : Fin 2)

def cellWeight (F : Domain → ℝ) (t : ℝ) (v : Site) : ℝ :=
  cellFactor ν k ℓ u * ∫ p in cube, F (t,cellArgument k ℓ o v p)

def read (F : Domain → ℝ) (t : ℝ) : Observable :=
  Signal.field (box r) (cellWeight ν k ℓ u o F t) i

theorem derivative_weight (h : ContDiff ℝ ∞ F) (t : ℝ) (v : Site) :
    HasDerivAt (fun s => cellWeight ν k ℓ u o F s v)
      (cellWeight ν k ℓ u o (time F) t v) t :=
  (cell_derivative h _ (cellArgument_continuous k ℓ o v) t).const_mul _

theorem read_derivative (h : ContDiff ℝ ∞ F) (t : ℝ) (σ : SpinConfiguration 2) :
    HasDerivAt (fun s => read ν r k ℓ u o i F s σ)
      (read ν r k ℓ u o i (time F) t σ) t :=
  HasDerivAt.fun_sum (u := box r) fun v _ =>
    (derivative_weight ν k ℓ u o h t v).mul_const ((σ v).val i)

private theorem spin_window (ν : Grid.Law) (i : Fin 2) (v : Site) :
    Window ν (fun σ => (σ v).val i) := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ v).val i) := by
    have he : (fun σ : SpinConfiguration 2 => (σ v).val i) =
        Signal.field {v} (fun _ => 1) i := by
      funext σ
      simp [Signal.field]
    rw [he]
    exact Signal.continuous_field _ _ _
  exact ⟨hc.measurable, fun n => (hc.abs.pow n).integrable_of_hasCompactSupport
    (.of_compactSpace _)⟩

theorem read_family (h : ContDiff ℝ ∞ F) :
    Family ν (read ν r k ℓ u o i F) := by
  change Family ν (fun s σ => ∑ v ∈ box r, cellWeight ν k ℓ u o F s v * (σ v).val i)
  apply Family.sum (ν := ν) (F := fun v s σ => cellWeight ν k ℓ u o F s v * (σ v).val i) (box r)
  intro v _
  exact (Family.scalar ν (continuous_iff_continuousAt.mpr fun t =>
    (derivative_weight ν k ℓ u o h t v).continuousAt)).mul (Family.fixed (spin_window ν i v))

def integrated (h : ContDiff ℝ ∞ F) : Flow.Curve ν where
  val := read ν r k ℓ u o i F
  vel := read ν r k ℓ u o i (time F)
  acc := read ν r k ℓ u o i (time (time F))
  values := read_family ν r k ℓ u o i h
  speeds := read_family ν r k ℓ u o i (smooth_time h)
  rates := read_family ν r k ℓ u o i (smooth_time (smooth_time h))
  diff := read_derivative ν r k ℓ u o i h
  next := read_derivative ν r k ℓ u o i (smooth_time h)

theorem cell_shift (hℓ : 0 < ℓ) (x : Point 2) (v : Site) (p : Point 2) :
    cellArgument k ℓ o v p - k • x = cellArgument k ℓ (o + ℓ • x) v p := by
  rw [cellArgument, cellArgument, ← sub_sub, smul_sub _ (_ - o) (ℓ • x),
    smul_smul, div_mul_cancel₀ _ hℓ.ne']

theorem read_eq (hℓ : 0 < ℓ) (x : Point 2) (t : ℝ) (f : C(Point 2, ℝ))
    (he : ∀ q, F (t,q) = f (q - k • x)) :
    read ν r k ℓ u o i F t = ⇑(sample ν r k ℓ u (o + ℓ • x) i f) := by
  change Signal.field (box r) _ i =
    Signal.field (box r) (fun v => cellForm ν k ℓ u (o + ℓ • x) v f) i
  apply congrArg (fun w => Signal.field (box r) w i)
  funext v
  simp only [cellWeight, he, cell_shift k ℓ o hℓ]
  rfl

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
