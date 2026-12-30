module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Cylinder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Cross
import Mathlib.Analysis.InnerProductSpace.Basic

/-! On one sample carrying the lattice spins and the limit field, the averaged
report converges in mean square to the entry of the tensor. The norms
converge and the pairings with a dense set of field readings converge. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Collision (State)
open Pair.Physical (localWindow)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open Recovery.Plane (Realization)
open Recovery.Plane.Transport (embed embedded)
open Recovery.Strong.Exterior (Cylinder)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Topology InnerProductSpace

/-- Convergence of the norms and of the pairings with moving approximations
of the limit gives strong convergence. -/
theorem strong_of_pairs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : ℕ → E} {X : E} (hn : Tendsto (fun u => ‖A u‖^2) atTop (𝓝 (‖X‖^2)))
    (hd : ∀ δ > 0, ∃ (Y : E) (B : ℕ → E), ‖X - Y‖ < δ ∧ Tendsto B atTop (𝓝 Y) ∧
      Tendsto (fun u => ⟪A u,B u⟫_ℝ) atTop (𝓝 ⟪X,Y⟫_ℝ)) : Tendsto A atTop (𝓝 X) := by
  have hbd : ∀ᶠ u in atTop, ‖A u‖ ≤ ‖X‖ + 1 := by
    have h₁ : ‖X‖^2 < (‖X‖+1)^2 := by nlinarith only [norm_nonneg X]
    filter_upwards [hn.eventually_le_const h₁] with u hu
    exact le_of_sq_le_sq hu (by positivity)
  have hp : Tendsto (fun u => ⟪A u,X⟫_ℝ) atTop (𝓝 (‖X‖^2)) := by
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    let c := ‖X‖ + 1
    have hc : 0 < c := by positivity
    obtain ⟨Y,B,hY,hB,hAB⟩ := hd (η/(4*c)) (by positivity)
    have hB' := (tendsto_iff_norm_sub_tendsto_zero.mp hB).eventually_lt_const
      (show 0 < η/(4*c) by positivity)
    filter_upwards [hbd,hB',Metric.tendsto_nhds.mp hAB (η/4) (by positivity)] with u h₁ h₂ h₃
    rw [Real.dist_eq] at h₃ ⊢
    have he : ⟪A u,X⟫_ℝ - ‖X‖^2 = ⟪A u,X-Y⟫_ℝ - ⟪A u,B u - Y⟫_ℝ + (⟪A u,B u⟫_ℝ - ⟪X,Y⟫_ℝ) - ⟪X,X-Y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_right]
      ring
    have hs (Z : E) (hZ : ‖Z‖ < η/(4*c)) (T : E) (hT : ‖T‖ ≤ c) : |⟪T,Z⟫_ℝ| ≤ η/4 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul hT hZ.le (norm_nonneg _) hc.le).trans_eq ?_
      field_simp
    have k₁ := hs _ hY _ h₁
    have k₂ := hs _ h₂ _ h₁
    have k₃ := hs _ hY X (by unfold c; linarith)
    rw [he]
    rw [abs_le] at k₁ k₂ k₃
    rw [abs_lt] at h₃ ⊢
    constructor <;> linarith
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hs : Tendsto (fun u => ‖A u - X‖^2) atTop (𝓝 0) := by
    have h₁ := (hn.sub (hp.const_mul 2)).add_const (‖X‖^2)
    refine (h₁.congr fun u => (norm_sub_sq_real (A u) X).symm).mono_right (congrArg 𝓝 ?_).le
    ring
  have h₂ := hs.sqrt
  rw [Real.sqrt_zero] at h₂
  exact h₂.congr fun u => Real.sqrt_sq (norm_nonneg _)

/-- A square-integrable function as a vector, and zero otherwise. -/
def vector {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → ℝ) : Lp ℝ 2 ρ :=
  open scoped Classical in if h : MemLp f 2 ρ then h.toLp f else 0

theorem vector_ae {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {f : Ω → ℝ} (h : MemLp f 2 ρ) :
    vector ρ f =ᵐ[ρ] f := by
  rw [vector,dite_eq_left h]
  exact h.coeFn_toLp

theorem vector_inner {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    ⟪vector ρ f,vector ρ g⟫_ℝ = ∫ ω, f ω * g ω ∂ρ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_ae hf,vector_ae hg] with ω h₁ h₂
  rw [Real.inner_apply,h₁,h₂]

/-- The averaged lattice report at a site, in physical units. -/
@[expose] def report (W : Grid.Window) (ν : State) (H : Grid.Marks) (k : ℕ) (M ε : ℝ) (n : ℕ) (v : Site)
    (i j : Fin 3) (σ : SpinConfiguration 2) : ℝ :=
  (n:ℝ)^3 * Grid.Net.reading W ν H k ((n:ℝ)*ε) M (shiftSpin v σ) i j

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hg : 4 ≤ (k:ℝ))
    {M : ℝ} (hM : 1 ≤ M)

include hν hg hM in
theorem report_lp {ε : ℝ} {n : ℕ} (h : 4 ≤ (n:ℝ)*ε) (v : Site) (i j : Fin 3) :
    MemLp (report W ν H k M ε n v i j) 2 ν.toMeasure :=
  (((Selection.Observation.Estimate.Discrete.Change.net_translates hν W H hg h hM).original
    i j).inBox.memLp.comp_measurePreserving
      ((Threshold.reflected hν).1.stationary v)).const_mul _

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure Q π G
      (fun u σ => (probeUnit ν S p (mesh (n u))).val • S (mesh (n u)) σ))

include hS hp hl hQ hν hg hM hn in
theorem strong_entry (ε : Spacing) {v : ℕ → Site} {x : Point 2}
    (hv : Tendsto (fun u => position (mesh (n u)) (v u)) atTop (𝓝 x)) (i j : Fin 3) :
    Tendsto (fun u => embed (r.mesh u) (vector ν.toMeasure (report W ν H k M ε.val (n u) (v u) i j)))
      atTop (𝓝 (embed r.field (entry Q W H k hk M ε x i j))) := by
  let z := probeUnit ν S p
  let e := fun u => mesh (n u)
  let ℓ := fun u => (n u:ℝ)*ε.val
  have he : Vanishing e := Response.mesh_vanishing.comp hn
  have hℓ : ∀ᶠ u in atTop, 4 ≤ ℓ u :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const ε.property).eventually_ge_atTop 4
  have ha : ∀ᶠ u in atTop, (e u).val * ℓ u = ε.val := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu
    rw [show (e u).val = _ from Response.mesh_val hu,inv_mul_cancel_left₀ (by positivity)]
  have hc := (Pair.Physical.conversion hν hS hp hn hl ε.property).2
  have hlim := Selection.probe_limit_of_tendsto hν hS hp he hl
  have hm : ∀ᶠ u in atTop, MemLp (report W ν H k M ε.val (n u) (v u) i j) 2 ν.toMeasure :=
    hℓ.mono fun u hu => report_lp hν W H k hg hM hu (v u) i j
  refine strong_of_pairs ?_ fun δ hδ => ?_
  · have h₁ := Pair.Physical.sample_limit W H k hk hν hS hlim he hℓ ha hc hg hM hv hv i j i j
    have h₂ : ‖embed r.field (entry Q W H k hk M ε x i j)‖^2 =
        Pair.Physical.ordinary Q (localWindow W Q ε.val) H k hk M ε x x i j i j := by
      rw [LinearIsometry.norm_map,← real_inner_self_eq_norm_sq]
      exact entry_inner hν hS hp hn hl hQ W H k hk hM ε x x i j i j
    rw [h₂]
    refine h₁.congr' ?_
    filter_upwards [hm,hn.eventually (eventually_gt_atTop 0)] with u h₃ h₄
    rw [LinearIsometry.norm_map,← real_inner_self_eq_norm_sq,vector_inner h₃ h₃,
      show (e u).val = _ from Response.mesh_val h₄,inv_inv,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [report]
    ring
  obtain ⟨y,⟨X,hX,hy⟩,hd⟩ := Metric.mem_closure_iff.mp
    (Recovery.Plane.Transport.total Q (entry Q W H k hk M ε x i j)) δ hδ
  have hi (u) : MemLp (X ∘ fun σ => (z (e u)).val • S (e u) σ) 2 ν.toMeasure :=
    hX.memLp_comp ν.toMeasure (r.measurable u)
  refine ⟨embed r.field y,fun u => embed (r.mesh u)
    (vector ν.toMeasure (X ∘ fun σ => (z (e u)).val • S (e u) σ)),?_,?_,?_⟩
  · rw [← map_sub,LinearIsometry.norm_map,← dist_eq_norm]
    exact hd
  · exact (Recovery.Plane.Transport.tendsto_iff (fun u => embedded (r.mesh u) (vector_ae (hi u)))
      (embedded r.field hy)).mpr (r.square hX)
  obtain ⟨L,_,col,g,h,hgc,hh,hval⟩ := cylinder_values hX
  have h₁ := weak_entry col g hν hS hp hn hl hQ W H k hk hg hM ε hv hgc hh i j
  have h₂ : ⟪embed r.field (entry Q W H k hk M ε x i j),embed r.field y⟫_ℝ =
      ∫ ω, entry Q W H k hk M ε x i j ω * h (values col g ω) ∂Q.toMeasure := by
    rw [LinearIsometry.inner_map_map,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hy] with ω hω
    rw [Real.inner_apply,hω,hval]
  rw [h₂]
  refine h₁.congr' ?_
  filter_upwards [hm] with u h₃
  rw [LinearIsometry.inner_map_map,vector_inner h₃ (hi u),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [report,Function.comp_apply,hval,z,e]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
