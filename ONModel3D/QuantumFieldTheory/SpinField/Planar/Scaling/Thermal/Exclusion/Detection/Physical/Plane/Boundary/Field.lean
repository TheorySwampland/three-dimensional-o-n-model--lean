module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeakZero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Rotated

/-! A signed weakly null angular reading pairs to zero against
every square-integrable magnetic vector on a fixed coupling. This
remains true after the moving rotation to the fixed plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch (Reading WeakZero)
open Recovery.Plane.Transport (embed embedded)
open Collar (Sample)
open scoped Topology InnerProductSpace BoundedContinuousFunction

local notation "Spin" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Spin} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {V : ι → Lp ℝ 2 ρ} {Z : ι → Reading} {b : ℕ → ℕ} {c : ℝ}

omit [IsProbabilityMeasure ρ] in
theorem pair_bound {X Y W : Lp ℝ 2 ρ} (hw : ‖W‖ ≤ 1) :
    dist ⟪W,X⟫_ℝ ⟪W,Y⟫_ℝ ≤ dist X Y := by
  rw [Real.dist_eq,← inner_sub_right,dist_eq_norm]
  exact (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) hw)

omit [IsProbabilityMeasure ρ] in
theorem pair_move (hv : ∀ i, ‖V i‖ ≤ 1) {Y : ι → Lp ℝ 2 ρ} {y : Lp ℝ 2 ρ}
    (hy : Tendsto (fun i => dist (Y i) y) l (𝓝 0))
    (hz : Tendsto (fun i => ⟪V i,Y i⟫_ℝ) l (𝓝 0)) :
    Tendsto (fun i => ⟪V i,y⟫_ℝ) l (𝓝 0) :=
  hz.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => pair_bound (hv i)) hy)

theorem weak_sample (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν)
    (hj : Tendsto j l atTop) (hm : ∀ i, Measurable (Z i)) (hz : WeakZero h l j Z)
    (hv : ∀ i, ‖V i‖ ≤ 1 ∧ ⇑(V i) =ᵐ[ρ] Z i ∘ π (j i)) (x : Lp ℝ 2 Q.toMeasure) :
    Tendsto (fun i => ⟪V i,embed r.field x⟫_ℝ) l (𝓝 0) := by
  have ht : ∀ y ∈ Recovery.Plane.Transport.tests Q,
      Tendsto (fun i => ⟪V i,embed r.field y⟫_ℝ) l (𝓝 0) := by
    rintro y ⟨Y,hY,hy⟩
    obtain ⟨M,_,hM⟩ := hY.bounded
    let T := BoundedContinuousFunction.ofNormedAddCommGroup Y hY.continuous M hM
    let X (n : ℕ) := ((r.square hY).varying n).toLp _
    have hx (n : ℕ) : ⇑(X n) =ᵐ[ρ] (Y ∘ Window.normalized h n) ∘ π n :=
      ((r.square hY).varying n).coeFn_toLp
    have hu := (Recovery.Plane.Transport.tendsto_iff hx (embedded r.field hy)).mpr (r.square hY)
    refine pair_move (Y := X ∘ j) (fun i => (hv i).1)
      ((tendsto_iff_dist_tendsto_zero.mp hu).comp hj) ((hz T).congr fun i => ?_)
    have hq : ρ.map (π (j i)) = vacuum := (r.mesh _).map_eq.trans
      (congrArg ProbabilityMeasure.toMeasure
        (free_unique hν NonGaussian.Threshold.free_at_chi))
    rw [← hq,integral_map (f := fun σ => T (Window.normalized h (j i) σ) * Z i σ)
      (r.mesh (j i)).measurable.aemeasurable
      ((T.continuous.measurable.comp (r.measurable (j i))).mul (hm i)).aestronglyMeasurable,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx (j i),(hv i).2] with ξ h₁ h₂
    dsimp only [Function.comp_apply]
    rw [Real.inner_apply,h₁,h₂,mul_comm]
    rfl
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (Recovery.Plane.Transport.total Q x) _ (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp (ht y hy) _ (half_pos he)] with i hi
  have h₁ := pair_bound (X := embed r.field x) (Y := embed r.field y) (hv i).1
  rw [LinearIsometry.dist_map] at h₁
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (h₁.trans_lt hxy) hi).trans_eq
    (add_halves ε))

open Stiffness.Markov (reindex reindex_symm)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply turn_preserving)
open Selection.Network.Eliminate.Origin.Rotated
open Selection.Letter.Packet.Field.Annulus (move moveEquiv)
open Recovery.Letter.Restart.Symmetry (point_linear)
open QFTInfra.Foundation

def axes (c : ℝ) : Field 2 ≃ᵐ Field 2 :=
  (moveEquiv (Pi.single 0 c)).trans (Turn.rotateEquiv Turn.axis).symm

private theorem rotated (h : Realizes ν S p u Q) (hS : IsRawField S) (n : ℕ) (σ : Spin) :
    Window.normalized h n (reindex (turn 0) σ) =
      (Turn.rotateEquiv Turn.axis).symm (Window.normalized h n σ) := by
  apply (Turn.rotateEquiv Turn.axis).injective
  rw [MeasurableEquiv.apply_symm_apply]
  have hv := mesh_rotate hS (probeUnit ν S p) (Window.mesh h n) frame (reindex (turn 0) σ)
  rw [site_frame,reindex_symm] at hv
  exact hv.symm

private theorem translated (m : ℕ) (σ : Spin) : reindex (turn m) σ =
    reindex (turn 0) (shift (Pi.single 0 (m:ℤ)) σ) := by
  funext y
  refine congrArg σ ?_
  change turn m y = (Pi.single 0 (m:ℤ):Site) + turn 0 y
  ext i
  fin_cases i <;> simp [turn_apply,sub_eq_add_neg]

theorem direct (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hb : Tendsto (fun n => (Window.mesh h n).val * (b n:ℝ)) atTop (𝓝 c)) :
    MeasurePreserving (axes c) Q.toMeasure Q.toMeasure ∧
      Sample h ρ (fun n => reindex (turn (b n)) ∘ π n) (axes c ∘ G) := by
  let e (n : ℕ) : Site := Pi.single 0 (b n : ℤ)
  let v : Point 2 := Pi.single 0 c
  have h₀ : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  have hv : Tendsto (fun i => Recovery.location (Window.mesh h i) (e i)) atTop (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases hi : i = 0
    · subst i
      simpa only [Recovery.location,e,v,Pi.single_eq_same,Int.cast_natCast] using hb
    simp [Recovery.location,e,v,hi]
  have hs := Recovery.Plane.Embedding.shifted r hν hS h₀ h.limit.1 hv
  have hr : MeasurePreserving (Turn.rotateEquiv Turn.axis) Q.toMeasure Q.toMeasure :=
    rotate_preserving hν hS h.limit.1
  have hx : MeasurePreserving (axes c) Q.toMeasure Q.toMeasure :=
    (MeasurePreserving.symm _ hr).comp (Recovery.Plane.stationary hν hS h₀ h.limit.1 v)
  refine ⟨hx,fun n => (turn_preserving hν _).comp (r.mesh n),
    hx.comp r.field,r.measurable,fun f => ?_⟩
  have eq (i : ℕ) (ξ : Ξ) :
      Window.normalized h i (reindex (turn (b i)) (π i ξ)) =
        (Turn.rotateEquiv Turn.axis).symm (Window.normalized h i (shift (e i) (π i ξ))) := by
    rw [translated,rotated h hS]
  simp only [Function.comp_apply,eq]
  exact hs.limit (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (point_linear Turn.axis).toContinuousLinearEquiv f)

theorem weak_turn (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hb : Tendsto (fun n => (Window.mesh h n).val * (b n:ℝ)) atTop (𝓝 c))
    (hj : Tendsto j l atTop) (hm : ∀ i, Measurable (Z i)) (hz : WeakZero h l j Z)
    (hv : ∀ i, ‖V i‖ ≤ 1 ∧ ⇑(V i) =ᵐ[ρ] Z i ∘ (Stiffness.Markov.reindex (turn (b (j i))) ∘ π (j i)))
    (x : Lp ℝ 2 Q.toMeasure) :
    Tendsto (fun i => ⟪V i,embed r.field x⟫_ℝ) l (𝓝 0) := by
  obtain ⟨ht,r'⟩ := direct r hν hS hb
  have ht' := MeasurePreserving.symm (axes c) ht
  have he : embed r'.field (embed ht' x) = embed r.field x := by
    apply Lp.ext
    refine (embedded r'.field (Lp.coeFn_compMeasurePreserving x ht')).trans
      (EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving x r.field).symm)
    exact .of_forall fun ξ => congrArg x ((axes c).symm_apply_apply (G ξ))
  rw [← he]
  exact weak_sample r' hν hj hm hz hv _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end
