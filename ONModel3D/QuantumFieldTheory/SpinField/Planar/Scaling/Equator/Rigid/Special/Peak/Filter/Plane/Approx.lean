module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Limit
import Mathlib.Tactic.FunProp

/-! Local operators give a core in the simultaneous graph of time,
dilation and opposite time on all jointly smooth vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set MeasureTheory
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Radial (Strong moved smooth near)
open Real (exp log)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {x y : H} {s t r b : ℝ}

private def coordinates (z : H × (Parameter →L[ℝ] H)) : H × H × H × H :=
  (z.1,z.2 (1,0,0),z.2 (0,1,0),z.2 (0,0,1))

private theorem continuous_coordinates :
    Continuous (coordinates (H := H)) := by
  unfold coordinates
  fun_prop

private theorem derivative (w : Parameter → H) (hw : DifferentiableAt ℝ w 0) (d : Parameter) :
    fderiv ℝ w 0 d = deriv (fun t : ℝ => w (t • d)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const d
  have h₁ : HasFDerivAt w (fderiv ℝ w 0) ((0:ℝ) • d) := by
    rw [zero_smul]
    exact hw.hasFDerivAt
  exact (h₁.comp_hasDerivAt (f := fun t : ℝ => t • d) 0 hd).deriv.symm

private theorem graph_jet (h : Relations U V l) (hx : DifferentiableAt ℝ (path U V l x) 0) :
    coordinates (Limit.jet (path U V l x)) = graph U V l x := by
  have h₀ : path U V l x 0 = x := by rw [path_eq,h.identity]; rfl
  have h₁ (t : ℝ) : path U V l x (t • ((1,0,0) : Parameter)) = U t x := by
    simp only [path_eq,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,h.axis_time]
  have h₂ (t : ℝ) : path U V l x (t • ((0,1,0) : Parameter)) = l t x := by
    simp only [path_eq,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,h.axis_scale]
  have h₃ (t : ℝ) : path U V l x (t • ((0,0,1) : Parameter)) = opposite U V t x := by
    simp only [path_eq,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,h.axis_other]
  simp only [coordinates,Limit.jet,h₀,derivative _ hx,h₁,h₂,h₃,graph]

private theorem chart (h : Relations U V l) (hx : ContDiffAt ℝ 1 (path U V l x) 0) :
    ContDiffAt ℝ 1 (Function.uncurry fun z q => path U V l (path U V l x q) z) (0,0) := by
  have h₀ : 0 < factor 0 0 := by simp [factor]
  have hs : ContDiffAt ℝ 1 (path U V l x) (product 0 0) := by rwa [product_zero]
  have hc : ContinuousAt (Function.uncurry factor) (0,0) := by
    unfold Function.uncurry factor
    fun_prop
  refine (hs.comp (f := fun z : Parameter × Parameter => product z.1 z.2) (0,0)
    ((product_smooth h₀).of_le (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (lt_mem_nhds h₀)] with z hz
  exact DFunLike.congr_fun (h.multiply (g := z.1) (q := z.2) hz) x

variable [CompleteSpace H] {G : Ground H}

private theorem average_path (h : Relations U V l) {f : Parameter → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (x : H) :
    path U V l (h.motion.average hf hc x) =
      fun z => ∫ q, f q • path U V l (path U V l x q) z := by
  funext z
  rw [Integrand.average_apply]
  change h.motion.value z (∫ q, f q • h.motion.value q x) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (h.motion.integrable_average hf hc x)]
  exact integral_congr_ae (.of_forall fun q =>
    (h.motion.value z).map_smul_of_tower (f q) (h.motion.value q x))

theorem Region.graph_closure (h : Region G U V l) (hr : 4 ≤ r)
    (hx : ContDiffAt ℝ 1 (path U V l x) 0) : graph U V l x ∈ closure (localGraph G U V l r) := by
  rw [← closure_closure]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hsmall⟩ := h.small_graph hr
  obtain ⟨η,hη,hnear⟩ := Metric.continuousAt_iff.mp
    (continuous_coordinates (H := H) |>.continuousAt (x := Limit.jet (path U V l x))) ε hε
  obtain ⟨f,hf,hc,hs,hd⟩ := Limit.approximate (F := fun z q => path U V l (path U V l x q) z)
    (chart h.toRelations hx) hδ hη
  have he : path U V l x 0 = x := by rw [path_eq,h.toRelations.identity]; rfl
  dsimp only at hd
  rw [he,← average_path h.toRelations hf.continuous hc x] at hd
  have hm := hnear hd.2
  rw [graph_jet h.toRelations hd.1,graph_jet h.toRelations (hx.differentiableAt (by simp))] at hm
  exact ⟨_,hsmall f hf hc hs x,(dist_comm ..).trans_lt hm⟩

/-- Approximate a jointly smooth vector by local operators and retain all
three first derivatives on the same sequence. -/
theorem Joint.approx (h : Region G U V l) (hr : 4 ≤ r)
    (hx : ContDiffAt ℝ 1 (path U V l x) 0) :
    ∃ A : ℕ → H →L[ℂ] H, (∀ n, Joint G U V l r (A n)) ∧
      Tendsto (fun n => A n G.vacuum) atTop (𝓝 x) ∧
      Tendsto (fun n => deriv (fun t => U t (A n G.vacuum)) 0) atTop (𝓝 (deriv (fun t => U t x) 0)) ∧
      Tendsto (fun n => deriv (fun t => l t (A n G.vacuum)) 0) atTop (𝓝 (deriv (fun t => l t x) 0)) ∧
      Tendsto (fun n => deriv (fun t => opposite U V t (A n G.vacuum)) 0) atTop
        (𝓝 (deriv (fun t => opposite U V t x) 0)) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (h.graph_closure hr hx)
  change ∀ n, ∃ A, Joint G U V l r A ∧ graph U V l (A G.vacuum) = u n at hu
  choose A hA he using hu
  have hm : Tendsto (fun n => graph U V l (A n G.vacuum)) atTop (𝓝 (graph U V l x)) :=
    ht.congr fun n => (he n).symm
  exact ⟨A,hA,hm.fst_nhds,hm.snd_nhds.fst_nhds,hm.snd_nhds.snd_nhds.fst_nhds,hm.snd_nhds.snd_nhds.snd_nhds⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
