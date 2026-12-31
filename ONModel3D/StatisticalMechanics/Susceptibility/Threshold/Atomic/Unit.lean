module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Truncation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Pairing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Polynomial

/-! A local observable with bounded fourth moments has a strong exterior
prediction. Its weak bulk limit gives the correct response on all exterior
words and bounds that response through a fixed interior cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State Observable Magnetic probe width ball)
open Bond.Single (vector predicted Germ)
open Bond.Single.Outer (predict)
open Bond.Single.Barrier.Compact (Weak weak from_strong prediction germ)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Planar.Recovery
open Planar.Recovery.Strong.Magnetic (info info_le)
open Planar.Recovery.Layer.Match.Sphere (Positive unit Row)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {Y : ℕ → Observable} {p : Ultrafilter ℕ}
    {w : Magnetic Q} {L : ℝ}

private theorem measurable {n : ℕ} (hn : 0 < n) {G : Observable}
    (hg : DependsOn G (ball ((n:ℝ)/16) : Set Site)) :
    AEStronglyMeasurable[Cell.information
      (location (reciprocal n hn) ⁻¹' Dual.cube unit)] (vector ν G) ν.toMeasure := by
  refine AEStronglyMeasurable.congr (f := G)
    (Cell.measurable_local G.continuous.measurable ?_).aestronglyMeasurable
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν.toMeasure G).symm
  intro σ τ he
  apply hg
  intro x hx
  apply he
  rw [Set.mem_preimage,Dual.cube,Metric.mem_ball,dist_zero_right]
  refine (Collision.norm_le_radius _).trans_lt ?_
  change radius (fun j => (reciprocal n hn).val * (x j:ℝ)) < 1/8/2
  rw [Bond.radius_sample,div_lt_iff₀ (Nat.cast_pos.mpr hn)]
  exact (Bond.mem_ball.mp hx).trans_eq (by ring)

private theorem inside (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q (dimension f Q))
    (hl : ∀ᶠ i in p, DependsOn (Y i) (ball ((u i:ℝ)/16) : Set Site))
    (hc : ∀ᶠ i in p, ‖vector ν (Y i)‖ ≤ L)
    (hw : Weak hS f h.pos p (fun i => vector ν (Y i)) w)
    (ho : Germ 1 (predict (1/4) w)) :
    AEStronglyMeasurable[info interior] (predict (1/4) w) Q.toMeasure := by
  refine Dual.shared (s := unit) (B := L) hν hS hf h sc (exterior_prediction ho)
    le_rfl fun z hz => ?_
  rw [Bond.Single.Outer.inner (region_mem (fun _ hx => hx) hz)]
  have hC : Continuous (fun y : Magnetic Q => restrict (Dual.cube unit) y) :=
    continuous_subtypeVal.comp (condExpL2 ℝ ℝ (info_le _)).continuous
  refine Read.exterior_induction (m := fun y =>
    |⟪w,y⟫_ℝ| ≤ L * ‖restrict (Dual.cube unit) y‖) hz
    (isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul hC.norm))
    fun F hF => ?_
  have ht := Dual.box_limit hν hS (vanishing_reciprocal h.strict h.pos)
    h.limit.1 (cluster_competes hν hS hf h.cluster).1
    (Planar.Recovery.Separation.Transfer.rectangular 0
      (show 0 < unit.val/8/2 by norm_num [unit])) hF
  refine le_of_tendsto_of_tendsto (hw F).abs ((ht.mono_left hk).const_mul L) ?_
  filter_upwards [hl,hc] with i hi hj
  let a := reciprocal (u i) (h.pos i)
  let A := location a ⁻¹' Dual.cube unit
  let Z := Bond.read ν hS f a F
  have he : ⟪vector ν (Y i),Z⟫_ℝ =
      ⟪vector ν (Y i),Dual.boxPrediction A Z⟫_ℝ := by
    rw [real_inner_comm,real_inner_comm (Dual.boxPrediction A Z)]
    exact (inner_condExpL2_eq_inner_fun (Cell.information_le A) Z _
      (measurable (h.pos i) hi)).symm
  rw [he]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))

theorem unit_norm (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    {x : Read.space Q (dimension f Q)}
    (hobs : Observed ν hS f Q (dimension f Q) h.pos p unit Y x)
    (hl : ∀ᶠ i in p, DependsOn (Y i) (ball ((u i:ℝ)/16) : Set Site))
    (hfour : ∃ C : ℝ, ∀ᶠ i in p, (∫ σ, Y i σ ^ 4 ∂ν.toMeasure) ≤ C) :
    Tendsto (fun i => Projection.D ν (Y i) (width 1 (u i))) (p : Filter ℕ) (𝓝 ‖x‖) := by
  obtain ⟨C,hC⟩ := hfour
  have ha : Bond.Single.Barrier.Compact.Approximation ν u p Y := by
    refine Compact.of_fourth (K := C) ?_ ?_
    · filter_upwards [hl] with i hi
      exact hi.mono (Finset.coe_subset.mpr
        (Bond.ball_mono (by linarith only [Nat.cast_nonneg (α := ℝ) (u i)] :
          (u i:ℝ)/16 ≤ (u i:ℝ)/8)))
    simpa only [Even.pow_abs (show Even 4 by decide)] using hC
  obtain ⟨L,hL,hb⟩ := Compact.bounded ha
  obtain ⟨w,_,hw⟩ := weak hS h.limit.1 hk hL.le hb
  have sc := (Equator.Rigid.Special.Radial.primary_dimension hν hS hf hQ).1
  have sys := Equator.Rigid.Special.Radial.primary_system hν hS hf hQ
  have hv := prediction hν hS hf h.strict.tendsto_atTop h.limit.1 hk sc ha hw
  have ho := germ hν hS hf h hk sc ha hv
  have hi := inside hν hS hf h hk sc hl hb hw ho
  have hp : Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf hQ.1 sys.covariance
  obtain ⟨z,hz,hn⟩ := Read.represent sys.positive sys.regular sys.moments
    sys.covariance hp sys.geometry hi (exterior_prediction ho)
  have he : x = z := by
    apply Read.equal_of_reads sys.geometry.conformal
    intro b
    let a := Read.atom b
    have hr := Read.reflected_value sys.regular.products a (dimension f Q)
    have hm := hr.measurable (Dual.remote_out (Read.block_inside Q a) _)
    rw [← hz a, Bond.Single.Outer.inner (region_mem (fun _ hx => hx) hm)]
    have ht := Read.polynomial_of_ae (Δ := dimension f Q) hS h unit a
      (v := Read.pull Q (Stress.Shear.Net.Window.reflected sys.regular.products
        (dimension f Q) 0 quarter a)) (by rw [Read.specimen,Row.shrink_unit]; exact hr)
    refine tendsto_nhds_unique (hobs b) ((Read.weak_strong hw (from_strong hk ht) hb).congr
      fun i => ?_)
    rw [real_inner_comm,vector,vector,ContinuousMap.inner_toLp]
    simp only [starRingEnd_apply,star_trivial,a]
  rw [he,hn]
  exact (hv.norm h.limit.1 hk).congr fun i => (Projection.D_eq_DX hν _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic
end
