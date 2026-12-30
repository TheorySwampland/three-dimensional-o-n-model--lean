module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Strip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Displacement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Schedule
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level.Strong
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read a bounded patch germ by original spins in a thin slab
of even height. Its displacement under the moving microscopic shift
has the bulk translation limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open QFTInfra.Foundation (Point)
open StatisticalMechanics (shift)
open Recovery Recovery.Plane
open Recovery.Plane.Transport (embed embedded)
open Recovery.Plane.Sheet (Strip)
open Recovery.Plane.Sheet.Height (evenHeight evenHeight_pos evenHeight_bounds evenHeight_even
  evenHeight_tendsto tube_sites)
open Recovery.Plane.Sheet.Mirror (reading_distance)
open Recovery.Plane.Footprint (patchGerm)
open Recovery.Plane.Footprint.Approximation (positiveTube positive_dense)
open Recovery.Separation.Transfer (Square)
open Equator.Loop.Time
open Selection.Letter.Packet.Field.Annulus (move)
open scoped RealInnerProductSpace
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z μ) {K : Set ℂ}

include r hS h

private theorem exists_sequence (X : Lp ℝ 2 μ.toMeasure) (hx : AEStronglyMeasurable[patchGerm μ K] X μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1) :
    ∃ (d : ℕ → ℝ) (F : ℕ → Config → ℝ), Tendsto d atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ Measurable (F n) ∧ (∀ σ, |F n σ| ≤ 1) ∧
        DependsOn (F n) (location (a n) ⁻¹' positiveTube K (d n))) ∧
      Square ρ (fun n => F n ∘ π n) (⇑X ∘ G) := by
  let q (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hq (j : ℕ) : 0 < q j := by dsimp [q]; positivity
  have htq : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Y hY hbY hXY using fun j =>
    positive_dense (Surface.stationary hS ⟨b,a,z,h⟩) X hx hb (hq j) (hq j)
  let row (j n : ℕ) : Ξ → ℝ := Y j ∘ Strong.Mesh.field S (fun _ => z n) (a n) ∘ π n
  have hr (j : ℕ) : Square ρ (row j) (Y j ∘ G) := r.square (hY j)
  obtain ⟨m,hm,hrow⟩ := Stress.Fixed.Shell.Visitor.diagonal fun j =>
    (hr j).limit.eventually_lt_const (hq j)
  let F (n : ℕ) : Config → ℝ := Y (m n) ∘ Strong.Mesh.field S (fun _ => z n) (a n)
  refine ⟨q ∘ m,F,htq.comp hm,?_,?_⟩
  · intro n
    refine ⟨hq _,(hY _).continuous.measurable.comp (r.measurable n),fun σ => hbY _ _,?_⟩
    exact Strong.Magnetic.local_lattice hS (fun _ => z n) (a n) (hY (m n)).measurable
  have hX := (Lp.memLp X).comp_measurePreserving r.field
  refine ⟨hX,fun n => (hr (m n)).varying n,?_⟩
  have hlim : Tendsto (fun n => 6*q (m n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (htq.comp hm).const_mul (6:ℝ)
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hlim
  filter_upwards [hrow] with n hn
  have hYp := (hY (m n)).memLp μ.toMeasure
  have hG := (hr (m n)).fixed
  have herror := Strong.Coupling.chain ((hr (m n)).varying n) hG hG hX
  simp only [Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0),
    integral_zero,add_zero] at herror
  rw [Strong.Extension.transport r.field hYp (Lp.memLp X)] at herror
  simp_rw [sub_sq_comm (Y (m n) _)] at herror
  change (∫ ξ, (row (m n) n ξ-X (G ξ))^2 ∂ρ) ≤ 6*q (m n)
  simp only [Function.comp_apply] at hn
  exact herror.trans (by linarith only [hn,hXY (m n)])

theorem exists_strip (X : Lp ℝ 2 μ.toMeasure)
    (hx : AEStronglyMeasurable[patchGerm μ K] X μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1) :
    ∃ A : Strip a K, Square ρ (fun n => A.F n ∘ π n) (⇑X ∘ G) := by
  obtain ⟨d,F,hd,hF,herr⟩ := exists_sequence r hS h X hx hb
  let w (n : ℕ) := evenHeight (a n) (d n)
  refine ⟨⟨d,w,F,hd,evenHeight_tendsto h.fine hd (fun n => (hF n).1.le),
    fun n => (hF n).1,fun n => evenHeight_pos (a n) (hF n).1,
    fun n => evenHeight_even (a n) (d n), fun n => (hF n).2.1,
    fun n => (hF n).2.2.1, fun n => ?_⟩,herr⟩
  exact (hF n).2.2.2.mono (tube_sites (evenHeight_bounds (a n) (hF n).1.le).1)

set_option maxHeartbeats 1200000 in
/-- The distance to the translated strip has its lattice limit at each positive
time, and the limiting distance vanishes as the time decreases to zero. -/
theorem displacement (A : Strip a K) (x : Lp ℝ 2 μ.toMeasure)
    (hA : Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G))
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧ ∀ s : ℝ, 0 < s →
      Tendsto (fun n => Real.sqrt (∫ σ,
        |A.F n σ - A.F n (shift (Pi.single 0 ((4 * Light.Plane.count t s n + A.w n : ℕ) : ℤ)) σ)| ^ 2
          ∂(XY.freeState (b n)).toMeasure)) U (𝓝 (f s)) := by
  let v (s : ℝ) : Point 2 := Pi.single 0 (2 * s)
  let hm := Surface.stationary hS ⟨b,a,z,h⟩
  let Y (s : ℝ) := embed (hm (v s)) x
  let f (s : ℝ) := dist x (Y s)
  refine ⟨f, ?_, fun s hs => ?_⟩
  · have h0 : Tendsto f (𝓝 0) (𝓝 0) := by
      apply tendsto_iff_seq_tendsto.mpr
      intro s hs
      have hv : Tendsto (fun n => v (s n)) atTop (𝓝 0) := by
        apply tendsto_pi_nhds.mpr
        intro j
        by_cases hj : j = 0
        · subst j
          simpa only [v, Pi.single_eq_same, Pi.zero_apply, mul_zero] using hs.const_mul 2
        simp [v, Pi.single_eq_of_ne hj]
      have ht := (tendsto_const_nhds (x := x)).dist (Level.strong hm hv x)
      change Tendsto (fun n => dist x (embed (hm (v (s n))) x)) atTop (𝓝 0)
      simpa only [dist_self] using ht
    exact h0.mono_left nhdsWithin_le_nhds
  let m (n : ℕ) : ℕ := 4 * Light.Plane.count t s n + A.w n
  let c (n : ℕ) : Site := Pi.single 0 (m n : ℤ)
  have hw : Tendsto (fun n => (a n).val * (A.w n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_comm] using A.height
  have htime : Tendsto (fun n => (a n).val * (m n : ℝ)) atTop (𝓝 (2 * s)) := by
    have h := ((Embedding.duration ht he hs).const_mul 2).add hw
    rw [add_zero] at h
    refine h.congr fun n => ?_
    simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hv : Tendsto (fun n => location (a n) (c n)) atTop (𝓝 (v s)) :=
    Embedding.time_position htime
  let q := Surface.Plane.shifted r hS h hv
  have hF (n : ℕ) : MemLp (A.F n) 2 (XY.freeState (b n)).toMeasure :=
    MemLp.of_bound (A.measurable n).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs (A.F n σ)).trans_le (A.bound n σ))
  let u (n : ℕ) := (hF n).toLp (A.F n)
  have hbase : Tendsto (fun n => embed (r.mesh n) (u n)) atTop (𝓝 (embed r.field x)) :=
    (Transport.tendsto_iff (fun n => embedded (r.mesh n) (hF n).coeFn_toLp)
      (Lp.coeFn_compMeasurePreserving x r.field)).mpr hA
  have hshift := Surface.Plane.relocate_real r q hbase
  have hfield : embed q.field x = embed r.field (Y s) := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving x q.field).trans
      (embedded r.field (Lp.coeFn_compMeasurePreserving x (hm (v s)))).symm
  rw [hfield] at hshift
  have hlimit := hbase.dist hshift
  rw [(embed r.field).dist_map] at hlimit
  refine (hlimit.mono_left hu).congr fun n => ?_
  calc
    _ = Real.sqrt (∫ ξ, |A.F n (π n ξ) - A.F n (shift (c n) (π n ξ))| ^ 2 ∂ρ) :=
      reading_distance (embedded (r.mesh n) (hF n).coeFn_toLp)
        (embedded (q.mesh n) (hF n).coeFn_toLp)
    _ = _ := by
      congr 1
      have hmeas : Measurable (fun σ => |A.F n σ - A.F n (shift (c n) σ)| ^ 2) :=
        ((A.measurable n).sub ((A.measurable n).comp
          (Surface.Plane.shift_preserves (b n) (c n)).measurable)).abs.pow_const 2
      rw [← (r.mesh n).map_eq]
      exact (integral_map (r.mesh n).measurable.aemeasurable hmeas.aestronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
