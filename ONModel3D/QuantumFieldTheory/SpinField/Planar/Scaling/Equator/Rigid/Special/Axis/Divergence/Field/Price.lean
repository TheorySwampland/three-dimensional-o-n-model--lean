module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The report tensor of small width lies near the hull of the Euclidean
products of local contractions, with an explicit weight. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Rotation (Plane)
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (rectangle localNet)
open Local (products Dominated near)
open Slice
open Pair.Physical (localWindow)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "E" => Light.Plane.Hilbert hν hv (ht.mono_left hu)
local notation "T" => Light.Plane.time hν hv (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν hv (ht.mono_left hu)

/-- The weight of the hull for one entry. -/
@[expose] def weight (W : Grid.Window) (k : ℕ) (M R : ℝ) (ε : Spacing) : ℝ :=
  let I := Grid.Net.Index k M
  let c := Signal.rate (cap W k)
  let B := max 2 (cap W k)
  Sensor.intensity k ε * (2 * (tuples I M 360 * bulk I c B R) + 2 * layerCost I c B M 360)

/-- The distance from the hull for one entry. -/
@[expose] def excess (W : Grid.Window) (k : ℕ) (M R : ℝ) (ε : Spacing) : ℝ :=
  let I := Grid.Net.Index k M
  let c := Signal.rate (cap W k)
  let B := max 2 (cap W k)
  Sensor.intensity k ε * (2 * (tuples I M 360 * (R⁻¹^6 * waste I c B)))

include r in
theorem pairMap_norm (b : ℝ) : ‖pairMap r hν hS ha hl hn hu hv ht he b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  rw [one_mul]
  have hs (Y : Lp ℂ 2 Q.toMeasure) : ‖state r hν hS ha hl hn hu hv ht he Y‖ ≤ ‖Y‖ := by
    change ‖Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he (Recovery.Plane.project Q Y)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact Submodule.norm_orthogonalProjectionOnto_apply_le _ Y
  refine max_le (hs X) ((hs _).trans_eq ?_)
  let Y := Lp.compMeasurePreservingₗᵢ ℂ (turn b) (turn_preserving hν hS ha hl b) X
  have h₁ : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp Y‖ = ‖Y‖ := by
    have hc := ContinuousLinearMap.coeFn_compLp (Complex.conjCLE : ℂ →L[ℝ] ℂ) Y
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae hc]
    congr 1
    exact eLpNorm_congr_norm_ae ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable Y)) (Lp.aestronglyMeasurable Y) (.of_forall fun w => Complex.norm_conj _)
  exact h₁.trans (LinearIsometry.norm_map _ X)

omit [IsProbabilityMeasure ρ] [MeasurableSpace Ξ] in
private theorem spot_le (x y : Point 2) : ‖spot y - spot x‖ ≤ Interaction.radius (y-x) := by
  have h := Transfer.norm_sub_le_event_radius (Reading.event y).1 (Reading.event x).1
    (Reading.event y).2 (Reading.event x).2
  rw [Prod.mk.eta,Prod.mk.eta,Reading.event.symm_apply_apply,Reading.event.symm_apply_apply] at h
  rwa [spot,spot,← map_sub,LinearIsometryEquiv.norm_map]

private theorem combined (M' : ℝ) (H : Grid.Marks) (W : Grid.Window) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (ε : Spacing)
    (x : Point 2) (s : Grid.Net.Public H) (θ : Grid.Net.Index k M' × Fin 2 → ℝ) (w : Field 2) :
    w (∑ u, θ u • (Sensor.table W H k hk M' 3 ε x s).signal u) =
      ∑ u, θ u * (Sensor.table W H k hk M' 3 ε x s).S u w := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ => map_smul w _ _

include r hn hu hv ht he in
theorem near_hull (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {n : ℕ → ℕ} (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) {M : ℝ} (hM : 1 ≤ M) (ε : Spacing)
    (x : Point 2) (i j : Fin 3) (hx : 203*ε.val*M ≤ x 0) {η : ℝ} (hη : 0 < η) {d e : ℂ}
    (hin : ∀ y : Plane, ‖y - spot x‖ < 203*ε.val*M + η → Slice.chart y ∈ rectangle d e)
    {R : ℝ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, Dominated (products T Ω {A | A ∈ localNet hν hv (ht.mono_left hu) (rectangle d e)} (x 0))
        (weight W k M R ε) y ∧
      ‖pair r hν hS ha hl hn hu hv ht he (x 0) (complexify Q (entry Q W H k hk M ε x i j)) - y‖ ≤
        excess W k M R ε + δ := by
  have hε : 0 < ε.val := ε.property
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hreg := FirstZero.cluster_regular hν hS hp hQ
  have hc := Signal.rate_pos (cap W k)
  have hB : 1 ≤ max 2 (cap W k) := one_le_two.trans (le_max_left ..)
  have hdes := design hν hS hp hn' hl' hQ W H k hk hM ε x
  have hval := hdes.affine_bound (C := 2) two_pos.le (Grid.entry_bound i j)
  obtain ⟨M₀,J₀,hrec⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hQ
  obtain ⟨T₀⟩ := Probe.traces hν hS hp hQ hrec.1
  have hint : 0 ≤ Sensor.intensity k ε := Sensor.intensity_nonneg k ε
  have hint' : 0 < Sensor.intensity k ε := by
    have : 0 < (k:ℝ) := zero_lt_one.trans_le hk
    unfold Sensor.intensity
    positivity
  let I := Grid.Net.Index k M
  have hdim := Grid.dimension_pos I
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hbulk : 0 < bulk I (Signal.rate (cap W k)) (max 2 (cap W k)) R := by
    have := Posterior.mixedCost_pos hc hB
    unfold bulk
    positivity
  have htup : 0 < tuples I M 360 := by unfold tuples; positivity
  have hlay := layerCost_nonneg I hc hB hM₀.le (by norm_num : (0:ℝ) ≤ 360)
  have hwaste : 0 ≤ waste I (Signal.rate (cap W k)) (max 2 (cap W k)) := by
    have h₁ := Posterior.mixedCost_pos hc hB
    have h₂ := Grid.noiseMoment_nonneg
    unfold waste
    positivity
  have hw : 0 < weight W k M R ε := by unfold weight; positivity
  have hex : 0 ≤ excess W k M R ε := by unfold excess; positivity
  refine near ?_ hw hex hδ fun l m hm => ?_
  · exact ⟨_,0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,rfl⟩
  have hm₀ : 0 ≤ m := (abs_nonneg _).trans (hm _ ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
    fun i => i.elim0,rfl⟩)
  let L := l.comp (pairMap r hν hS ha hl hn hu hv ht he (x 0))
  have hL : ‖L‖ ≤ ‖l‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pairMap_norm r hν hS ha hl hn hu hv ht he _))
  have htest (s : Grid.Net.Public H) :
      Tested (Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x s) Q L m := by
    intro θ α v hv'
    let D := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x s
    let F : SpinTest 2 := ∑ u, θ u • D.signal u
    let K := ⋃ u, tsupport ⇑(D.signal u)
    have hsig (u : I × Fin 2) := hdes.supported s u
    have hK : IsCompact K := isCompact_iUnion fun u => (hsig u).1
    have hFK : Function.support ⇑F ⊆ K := by
      intro y hy
      by_contra hn₀
      refine hy ?_
      have h₀ (u : I × Fin 2) : D.signal u y = 0 := by
        by_contra h
        exact hn₀ (Set.mem_iUnion.mpr ⟨u,subset_tsupport _ h⟩)
      change (∑ u, θ u • D.signal u : SpinTest 2) y = 0
      rw [sum_apply]
      exact Finset.sum_eq_zero fun u _ => by rw [smul_apply,h₀,smul_zero]
    have hF : HasCompactSupport ⇑F := .of_support_subset_isCompact hK hFK
    have hFK' : tsupport ⇑F ⊆ K := closure_minimal hFK hK.isClosed
    have hX : ⇑v =ᵐ[Q.toMeasure] fun w => Complex.exp (Complex.I * (α + w F : ℝ)) := by
      filter_upwards [hv'] with w hw'
      rw [hw',combined M H _ k hk ε x s θ w]
    refine exponent r hν hS ha hl hn hu hv ht he hp hQ T₀ hF (b := x 0)
      ((by positivity : 0 < 203*ε.val*M).trans_le hx) hη (d := d) (e := e) (fun y hy => ?_) α hX l m hm
    obtain ⟨u,hyu⟩ := Set.mem_iUnion.mp (hFK' hy)
    have hrad := (hsig u).2 y hyu
    have h₀ : |y 0 - x 0| < x 0 := by
      have := (norm_le_pi_norm (y-x) 0).trans (Collision.norm_le_radius (y-x))
      rw [Pi.sub_apply,Real.norm_eq_abs] at this
      exact (this.trans_lt hrad).trans_le hx
    refine ⟨⟨by linarith only [(abs_lt.mp h₀).1],by linarith only [(abs_lt.mp h₀).2]⟩,fun z hz => hin z ?_⟩
    have h₁ := norm_sub_le_norm_sub_add_norm_sub z (spot y) (spot x)
    linarith only [h₁,hz,spot_le x y,hrad]
  have hprice := plan_price hval hreg (Grid.Net.law H).toMeasure (Sensor.intensity k ε) hR hm₀ htest
  change |L (complexify Q (entry Q W H k hk M ε x i j))| ≤ _
  refine hprice.trans ?_
  rw [abs_of_nonneg hint,show (180:ℝ)*2 = 360 by norm_num]
  have h₁ : ‖L‖ * (R⁻¹^6 * waste I (Signal.rate (cap W k)) (max 2 (cap W k))) ≤
      ‖l‖ * (R⁻¹^6 * waste I (Signal.rate (cap W k)) (max 2 (cap W k))) :=
    mul_le_mul_of_nonneg_right hL (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right h₁ _) htup.le) two_pos.le) _) hint).trans_eq ?_
  unfold weight excess
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
