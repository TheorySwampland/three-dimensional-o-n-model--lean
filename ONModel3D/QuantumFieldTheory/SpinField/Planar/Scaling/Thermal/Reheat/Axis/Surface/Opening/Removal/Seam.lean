module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Delete a seam by comparing conditional forecasts on the
common coupling. Each fixed three-dimensional neighborhood gives
a bounded local reading of the limiting planar germ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Finset StatisticalMechanics
open Recovery Recovery.Plane
open Recovery.Plane.Hole.Seam.Geometry (base)
open Recovery.Plane.Hole.Reduce (view prediction_gap depends)
open Recovery.Plane.Seam (full_of_finite)
open Opening.Exterior.Seam (endpoint_cost)
open Recovery.Cell (information)
open Recovery.Plane.Footprint (planeLift)
open Recovery.Strong.Magnetic (info)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Planar.Stress.Fixed.Gap.Report (Test)
open scoped Topology

section Cost

variable {B : ℕ → Band} {a : ℕ → Spacing} {u v : ℂ}
    {δ M ε : ℝ}

theorem remove (hc : Guard.Corner) (hs : Guard.Thin)
    (ha : Tendsto (fun i => (a i).val) atTop (𝓝 0))
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B i)) atTop (𝓝 0))
    (huv : u.im ≤ v.im) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hbot : -(M-1) < u.im-δ) (htop : v.im+δ < M-1) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ (K : Finset Site) (F : SpinConfiguration 2 → ℝ),
      Test F 1 → DependsOn F (K : Set Site) →
      (∀ y ∈ K, u.im-δ/2 ≤ (a i).val*(y 2:ℝ) ∧ (a i).val*(y 2:ℝ) ≤ v.im+δ/2) →
      (∫ σ, ((XY.freeState (B i)).toMeasure[F | information (Hole.Seam.lattice a u v δ M w i)] σ -
        (XY.freeState (B i)).toMeasure[F | information (base (a i) u v δ M)] σ)^2 ∂(XY.freeState (B i)).toMeasure) ≤ ε := by
  obtain ⟨b₂,hb₂,hend⟩ := endpoint_cost hc ha hmass (d := δ/4) (ε := ε/20)
    (by positivity) (by positivity)
  let d := min (δ/8) (min (b₂/2) (min ((u.im-δ+(M-1))/4) ((M-1-(v.im+δ))/4)))
  have hd : 0 < d := by
    dsimp only [d]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by linarith only [hbot]) (by linarith only [htop])))
  have hdδ : d < δ/4 := (min_le_left ..).trans_lt (by linarith only [hδ])
  have hd₂ : 2*d ≤ b₂ := by
    have h : d ≤ b₂/2 := (min_le_right ..).trans (min_le_left ..)
    linarith only [h]
  have hd₃ : -(M-1)+2*d ≤ u.im-δ := by
    have h : d ≤ (u.im-δ+(M-1))/4 :=
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
    linarith only [h,hbot]
  have hd₄ : v.im+δ ≤ M-1-2*d := by
    have h : d ≤ (M-1-(v.im+δ))/4 :=
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
    linarith only [h,htop]
  obtain ⟨b₁,hb₁,hthin⟩ := thin_cost hs ha hmass hM hd (ε := ε/20) (by positivity)
  have hb : 0 < min (b₁/2) (d/4) := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hb] with w hw
  have hw₁ : w ≤ d/4 := hw.2.le.trans (min_le_right ..)
  have hw₂ : 2*w ≤ b₁ := by
    have h := hw.2.le.trans (min_le_left (b₁/2) (d/4))
    linarith only [h]
  filter_upwards [hend,hthin] with i hiEnd hiThin K F hF hdep hK
  let S := base (a i) u v δ M
  let T := Hole.Seam.lattice a u v δ M w i \ S
  have hsub : S ⊆ Hole.Seam.lattice a u v δ M w i := by
    intro x hx
    obtain ⟨z,hz,h⟩ := hx
    exact ⟨z,Or.inl hz,h⟩
  have he : S ∪ T = Hole.Seam.lattice a u v δ M w i := Set.union_sdiff_cancel hsub
  rw [← he]
  apply full_of_finite hF
  intro J Q hJ hQ
  apply finite_cover (B i) huv hd hdδ hw₁ hd₃ hd₄ hw₂ hd₂ hε hiThin hiEnd hJ _ hK hF hdep
  intro x hx
  have hq := hQ hx
  rcases Hole.Seam.Geometry.lattice_subset a u v δ M w d i hq.1 with h|h
  · exact h.elim (fun h' => (hq.2 h').elim) Or.inl
  · exact Or.inr h

end Cost

section Project

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {π : ℕ → Ξ → SpinConfiguration 2}
    (hπ : ∀ i, MeasurePreserving (π i) ρ (XY.freeState (b i)).toMeasure)

omit [IsProbabilityMeasure ρ] in
theorem converge {U : Filter ℕ} {x : Lp ℝ 2 ρ} {z y : ℕ → Lp ℝ 2 ρ} {A : ℕ → Set Site}
    (hz : Tendsto z U (𝓝 x)) (hy : Tendsto y U (𝓝 x))
    (ha : ∀ i, y i ∈ view (hπ i) (A i)) :
    Tendsto (fun i => (view (hπ i) (A i)).starProjection (z i)) U (𝓝 x) := by
  have hd := (hz.dist hy).add (hy.dist (tendsto_const_nhds (x := x)))
  rw [dist_self,zero_add] at hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hd
  refine (dist_triangle _ (y i) x).trans (add_le_add ?_ le_rfl)
  have h := (view (hπ i) (A i)).norm_starProjection_apply_le (z i - y i)
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr (ha i)] at h
  simpa only [dist_eq_norm] using h

/-- The small record stays fixed while the larger record and the
accuracy of its prediction may be chosen for each tolerance. -/
theorem project {U : Filter ℕ} {x : Lp ℝ 2 ρ} {z : ℕ → Lp ℝ 2 ρ}
    {F : ℕ → SpinConfiguration 2 → ℝ} (B : ℕ → Set Site)
    (hf : ∀ i, MemLp (F i) 2 (XY.freeState (b i)).toMeasure)
    (he : ∀ i, ⇑(z i) =ᵐ[ρ] F i ∘ π i)
    (hz : Tendsto z U (𝓝 x))
    (hg : ∀ ε : ℝ, 0 < ε → ∃ A : ℕ → Set Site,
      (∃ y : ℕ → Lp ℝ 2 ρ, (∀ i, y i ∈ view (hπ i) (A i)) ∧ Tendsto y U (𝓝 x)) ∧
      ∀ᶠ i in U, (∫ σ, ((XY.freeState (b i)).toMeasure[F i | Cell.information (A i)] σ -
        (XY.freeState (b i)).toMeasure[F i | Cell.information (B i)] σ)^2 ∂(XY.freeState (b i)).toMeasure) ≤ ε) :
    ∃ y : ℕ → Lp ℝ 2 ρ, (∀ i, y i ∈ view (hπ i) (B i)) ∧ Tendsto y U (𝓝 x) := by
  refine ⟨fun i => (view (hπ i) (B i)).starProjection (z i),
    fun i => Submodule.starProjection_apply_mem _ _,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨A,⟨y,ha,hy⟩,hA⟩ := hg _ (sq_pos_of_pos (half_pos hε))
  have ht := converge hπ hz hy ha
  filter_upwards [hA,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi hix
  rw [← prediction_gap (hπ i) (hf i) (he i)] at hi
  have hd := (sq_le_sq₀ dist_nonneg (half_pos hε).le).mp hi
  rw [dist_comm] at hd
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt hd hix).trans_eq
    (add_halves ε))

end Project

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (heat : Reheat.Realization S b a z μ)
    {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im)
    {h : Lp ℝ 2 μ.toMeasure}
    (hB : h ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.rectangle u v))
      2 μ.toMeasure) (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

include hS heat hre him hB hb

theorem tests (n : ℕ) :
    ∃ (F : ℕ → SpinConfiguration 2 → ℝ) (y : ℕ → Lp ℝ 2 ρ),
      (∀ i, Test (F i) 1) ∧
      (∀ i, DependsOn (F i) (location (a i) ⁻¹' Local.neighborhood u v n)) ∧
      (∀ i, ⇑(y i) =ᵐ[ρ] F i ∘ π i) ∧ Tendsto y atTop (𝓝 (Transport.embed r.field h)) := by
  let D := Local.neighborhood u v n
  have hD := Opening.box r hS heat (Local.neighborhood_rectangular hre him n)
  have hle : Separation.Boundary.germ (planeLift '' Local.rectangle u v) ≤ info D := by
    rw [Local.germ_eq hre him]
    exact iInf_le _ n
  have hx : h ∈ Transport.record μ.toMeasure hD.limit := lpMeas_mono μ.toMeasure hle hB
  have ht := Opening.germ_limit (J := ⟨info D,hD.limit⟩) r hD
    (tendsto_const_nhds (x := Transport.embed r.field h))
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at ht
  have hb' : ∀ᵐ ξ ∂ρ, |Transport.embed r.field h ξ| ≤ 1 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving h r.field,
      r.field.quasiMeasurePreserving.ae hb] with ξ hξ hξ'
    rw [show Transport.embed r.field h ξ = _ from hξ]
    exact hξ'
  choose F hf hF he using fun i =>
    Contact.bounded_realization (r.mesh i) (hD.le i) zero_le_one hb'
  exact ⟨F,_,fun i => ⟨(hf i).mono (hD.le i) le_rfl,hF i⟩,fun i => depends (hf i),he,ht⟩

include hu in
/-- A test on one fixed three-dimensional neighborhood suffices to
delete observations whose conditional prediction gain tends to zero. -/
theorem step (n : ℕ) (B : ℕ → Set Site)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ A : ℕ → Set Site,
      (∃ y : ℕ → Lp ℝ 2 ρ, (∀ i, y i ∈ view (r.mesh i) (A i)) ∧
        Tendsto y U (𝓝 (Transport.embed r.field h))) ∧
      ∀ᶠ i in U, ∀ F : SpinConfiguration 2 → ℝ, Test F 1 →
        DependsOn F (location (a i) ⁻¹' Local.neighborhood u v n) →
          (∫ σ, ((XY.freeState (b i)).toMeasure[F | Cell.information (A i)] σ -
            (XY.freeState (b i)).toMeasure[F | Cell.information (B i)] σ)^2 ∂(XY.freeState (b i)).toMeasure) ≤ ε) :
    ∃ y : ℕ → Lp ℝ 2 ρ, (∀ i, y i ∈ view (r.mesh i) (B i)) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  obtain ⟨F,z₀,hF,hd,he,hz⟩ := tests r hS heat hre him hB hb n
  have hf (i : ℕ) : MemLp (F i) 2 (XY.freeState (b i)).toMeasure :=
    MemLp.of_bound (hF i).1.aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le ((hF i).2 σ))
  refine project r.mesh B hf he (hz.mono_left hu) ?_
  intro ε hε
  obtain ⟨A,hA,hloss⟩ := hg ε hε
  exact ⟨A,hA,hloss.mono fun i hi => hi (F i) (hF i) (hd i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal
end
