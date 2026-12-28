module

public import UniqueCFT.Analysis.Rigidity.Chain.Norm
public import UniqueCFT.Analysis.Rigidity.Straighten

/-! Restrict a simultaneous contraction in the ambient product to the
graph of the residual. Comparison to the horizontal plane controls the
residual along each projected path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Metric Set UniqueCFT.Rigidity
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A contraction preserving the graph and its zero-coordinate plane.
The ambient height function is zero, so there is no assumption on how
the residual varies during contraction. -/
structure GraphContraction (T : Set (E × F)) (f : E → F)
    extends ControlledCone T (fun _ => (0:ℝ)) where
  drop : ∀ x, (x,f x) ∈ T → (x,0) ∈ T
  plane : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, (x,0) ∈ T → (path t (x,0)).2 = 0
  graph : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, (x,f x) ∈ T →
    (path t (x,f x)).2 = f (path t (x,f x)).1

variable {T : Set (E × F)} {f : E → F}

def GraphContraction.project (q : GraphContraction T f)
    (hz : f 0 = 0) (ht : (0,0) ∈ T)
    (hl : ∀ x, (x,f x) ∈ T → ∀ y, (y,f y) ∈ T → ‖f x-f y‖ ≤ ‖x-y‖) :
    ControlledCone {x | (x,f x) ∈ T} (fun x => ‖f x‖) where
  path t x := (q.path t (x,f x)).1
  C := q.C
  one := q.one
  start x hx := congrArg Prod.fst (q.start (x,f x) hx)
  finish x hx := congrArg Prod.fst (q.finish (x,f x) hx)
  stays := by
    intro t ht x hx
    change ((q.path t (x,f x)).1, f (q.path t (x,f x)).1) ∈ T
    rw [← q.graph t ht x hx]
    exact q.stays t ht (x,f x) hx
  height := by
    intro t ht x hx
    have hp := q.drop x hx
    have h := (norm_snd_le _).trans (q.space t ht (x,f x) hx (x,0) hp)
    rw [Prod.snd_sub,q.plane t ht x hp,q.graph t ht x hx,sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.mpr ?_) q.toControlledCone.pos.le)
    change ‖x-x‖ ≤ ‖f x‖ ∧ ‖f x-0‖ ≤ ‖f x‖
    simp
  speed := by
    intro x hx s hs t ht'
    have h := hl x hx 0 (by rwa [hz])
    rw [hz,sub_zero,sub_zero] at h
    exact (norm_fst_le _).trans ((q.speed (x,f x) hx s hs t ht').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_prod_le_iff.mpr ⟨le_rfl,h⟩) q.toControlledCone.pos.le) (abs_nonneg _)))
  space := by
    intro t ht x hx y hy
    exact (norm_fst_le _).trans ((q.space t ht (x,f x) hx (y,f y) hy).trans
      (mul_le_mul_of_nonneg_left (norm_prod_le_iff.mpr ⟨le_rfl,hl x hx y hy⟩)
        q.toControlledCone.pos.le))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- For an analytic flat residual, the short paths follow from the gradient
estimate independently of the ambient contraction. -/
theorem contraction_of_graph (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hd : HasStrictFDerivAt f (0 : E →L[ℝ] F) 0)
    (hgeom : ∀ r > (0:ℝ), ∃ T ∈ 𝓝 (0:E × F), T ⊆ closedBall 0 r ∧
      Nonempty (GraphContraction T f)) :
    LocalContraction (fun x => ‖f x‖) := by
  have hsmall : ∀ᶠ z : E × E in 𝓝 (0,0), ‖f z.1 - f z.2‖ ≤ ‖z.1-z.2‖ := by
    simpa only [zero_apply,sub_zero,one_mul] using hd.isLittleO.bound one_pos
  obtain ⟨s,hs,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hsmall
  rw [← closedBall_prod_same] at hb
  intro r hr
  obtain ⟨T,hT,ht,⟨q⟩⟩ := hgeom (min r s) (lt_min hr hs)
  let S := {x | (x,f x) ∈ T}
  have hg : ContinuousAt (fun x => (x,f x)) 0 := continuousAt_id.prodMk hf.continuousAt
  have hS : S ∈ 𝓝 (0:E) := hg.preimage_mem_nhds (by simpa only [hz,Prod.mk_zero_zero] using hT)
  have hsub : S ⊆ closedBall (0:E) (min r s) := by
    intro x hx
    have hu := ht (show (x,f x) ∈ T from hx)
    rw [mem_closedBall,dist_zero_right] at hu ⊢
    exact (norm_fst_le (x,f x)).trans hu
  have hss := hsub.trans (closedBall_subset_closedBall (min_le_right _ _))
  refine ⟨S,hS,hsub.trans (closedBall_subset_closedBall (min_le_left _ _)),
    ⟨q.project hz (mem_of_mem_nhds hT) ?_⟩,Passage.of_analytic hf hz hS⟩
  exact fun x hx y hy => @hb (x,y) ⟨hss hx,hss hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
