module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Continuity.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Integral
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Continuous

/-! The initial test is continuous in the incoming coordinates. A fixed
integrable majorant handles both collision diagonals in the quadratic coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction
open Stress.Insertion.Radial (Good)
open Dose.Neutral.Fourier (cosine)
open Dose.Leg (Geometry)
open Uniqueness.Rank.Radial Angular
open Angular.Initial (Region cost singularity)
open scoped Topology

variable {K : Kernel 2} {Δ : ℝ} {a : Sheet} {n m : ℕ}

private theorem wedge_at {X : Type*} [TopologicalSpace X] {u : X}
    (g : Geometry K Δ) (q r : Fin n → Bool) (s : Fin m → Bool)
    {x : X → Config 2 n} {y : X → Config 2 m}
    (hx : Continuous x) (hy : Continuous y) (hg : Good (Fin.append (x u) (y u))) :
    ContinuousAt (fun v => Double.wedge (cosine K Δ (x v) q)
      (Initial.join K Δ r s (x v) (y v))) u := by
  have hc : Continuous (fun v => Fin.append (x v) (y v)) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact (continuous_apply i).comp hx
    | right i => simp only [Fin.append_right]; exact (continuous_apply i).comp hy
  have hgood : Good (x u) := by
    refine ⟨(Fin.append_injective_iff.mp hg.1).1, fun i => ?_, fun i => ?_⟩
    · simpa only [Fin.append_left] using hg.2.1 (Fin.castAdd _ i)
    · simpa only [Fin.append_left] using hg.2.2 (Fin.castAdd _ i)
  have hcos q := (Initial.cosine_at g hg q).tendsto.comp (hc.tendsto u)
  exact Double.wedge_limit ((Initial.cosine_at g hgood q).tendsto.comp (hx.tendsto u))
    (((hcos (Fin.append r s)).add (hcos (Fin.append (fun i => !(r i)) s))).const_smul (1/2 : ℝ))

private theorem linear_pair_at (g : Geometry K Δ) (q : Fin n → Bool)
    {z : Config 2 n} {p : Location} (hp : Good (Fin.append (two p) z)) :
    ContinuousAt (fun v : Config 2 n × Location => linearAt K Δ q v.1 v.2) (z,p) :=
  wedge_at g ![true,false] ![true,false] q (continuous_two.comp continuous_snd) continuous_fst hp

private theorem quadratic_at (g : Geometry K Δ) (q : Fin n → Bool)
    {z : Config 2 n} {u : Location × Location} (hu : Good (Fin.append (four u) z)) :
    ContinuousAt (fun z => quadraticAt K Δ q z u) z := by
  have h (b : Bool) : ContinuousAt (fun z => pieceAt K Δ q z u b) z :=
    wedge_at g (signs4 b) (signs4 (!b)) q continuous_const continuous_id hu
  exact ((h true).add (h false)).const_smul (1/2 : ℝ)

set_option maxHeartbeats 500000 in
theorem start_continuous (p : Angular.Profile K Δ) (hu : Δ ≤ 3/4) (R : Region a)
    (hne : R.site.Nonempty) {κ : Location → ℝ} (hκ : Continuous κ) (t : ℝ) :
    ContinuousAt (fun z : Config 2 a.n => startAt K Δ R κ t z) a.z := by
  obtain ⟨T, hTn, hTc, hT, M, hM⟩ := bounded_neighborhood Δ R hne
  let L (z : Config 2 a.n) (x : Location) := κ x • linearAt K Δ a.q z x
  let Q (z : Config 2 a.n) (u : Location × Location) :=
    (κ u.1 * κ u.2) • quadraticAt K Δ a.q z u
  have hb : ContinuousAt (basicAt K Δ a.q) a.z :=
    Double.wedge_limit tendsto_const_nhds (Initial.cosine_at p.geometry a.good a.q).tendsto
  have hLjoint : ContinuousOn (fun x : Config 2 a.n × Location => L x.1 x.2) (T ×ˢ R.site) := by
    refine (hκ.comp continuous_snd).continuousOn.smul ?_
    intro x hx
    exact (linear_pair_at p.geometry a.q ((moveRegion R (hT x.1 hx.1)).pair hx.2)).continuousWithinAt
  obtain ⟨B, hB⟩ := (hTc.prod R.site_compact).exists_bound_of_continuousOn hLjoint
  have hl : ContinuousAt (fun z => ∫ x in R.site, L z x) a.z := by
    refine tendsto_integral_filter_of_dominated_convergence (F := L) (f := L a.z) (fun _ => B) ?_ ?_
      (integrableOn_const R.site_compact.measure_lt_top.ne) ?_
    · filter_upwards [hTn] with z hz
      exact (Initial.first_integrable p.geometry (moveRegion R (hT z hz)) hκ).aestronglyMeasurable
    · filter_upwards [hTn] with z hz
      exact (ae_restrict_mem R.site_compact.measurableSet).mono fun x hx => hB (z,x) ⟨hz,hx⟩
    · filter_upwards [ae_restrict_mem R.site_compact.measurableSet] with x hx
      have hc : ContinuousAt (fun z => linearAt K Δ a.q z x) a.z :=
        wedge_at p.geometry ![true,false] ![true,false] a.q
          (x := fun _ : Config 2 a.n => two x) (y := id) continuous_const continuous_id (R.pair hx)
      exact (tendsto_const_nhds (x := κ x)).smul hc.tendsto
  have hκ2 : Continuous (fun u : Location × Location => κ u.1 * κ u.2) :=
    (hκ.comp continuous_fst).mul (hκ.comp continuous_snd)
  obtain ⟨C, hC⟩ := R.square_compact.exists_bound_of_continuousOn hκ2.continuousOn
  have hs : IntegrableOn (singularity Δ) R.square :=
    pair_integrable (lt_trans (by norm_num) p.lower) hu _ _ R.compact_left R.compact_right
  have hq : ContinuousAt (fun z => ∫ u in R.clear, Q z u) a.z := by
    refine tendsto_integral_filter_of_dominated_convergence (F := Q) (f := Q a.z)
      (fun u => (C * (cost M 4 * cost M (4+a.n))) * singularity Δ u) ?_ ?_
        ((hs.mono_set Set.inter_subset_left).const_mul _) ?_
    · filter_upwards [hTn] with z hz
      exact (Initial.second_integrable p hu (moveRegion R (hT z hz)) hne hκ).aestronglyMeasurable
    · filter_upwards [hTn] with z hz
      filter_upwards [ae_restrict_mem R.clear_measurable] with u hu'
      change ‖(κ u.1 * κ u.2) • quadraticAt K Δ a.q z u‖ ≤ _
      rw [norm_smul, mul_assoc C]
      exact mul_le_mul (hC u hu'.1) (Initial.quadratic_bound p (hM z hz) hu') (norm_nonneg _)
        ((norm_nonneg _).trans (hC u hu'.1))
    · filter_upwards [ae_restrict_mem R.clear_measurable] with u hu'
      exact (tendsto_const_nhds (x := κ u.1 * κ u.2)).smul
        (quadratic_at p.geometry a.q (R.quad hu')).tendsto
  exact (hb.add (hl.const_smul (2*t))).add (hq.const_smul (t^2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
end
