module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strict

/-! The two real spin components give twice the axial profile in the physical susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical Filter NonGaussian Collision MeasureTheory
open QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ → ℕ} {ε : ℝ}


open Harmonic.Volume (off avoid)
open Box (charge charge_limit dominated clipped_integral)

def mass (Q : FieldLaw 2) (ε : ℝ) :=
  ∫ x : Point 2 in Metric.closedBall 0 (2*ε), 2 * line Q (Interaction.radius x)

private theorem positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q)) (hε : 0 < ε)
    (hi : IntegrableOn (fun x => 2 * line Q (Interaction.radius x))
      (Metric.closedBall (0 : Point 2) (2*ε))) : 0 < mass Q ε := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,mesh_vanishing.comp hn,hl⟩
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hs := hg.strict hν hS hp hQ
  let f (x : Point 2) := 2 * line Q (Interaction.radius x)
  have hpos (x : Point 2) (hx : x ≠ 0) : 0 < f x :=
    mul_pos two_pos (hs.positive _ (radius_pos hx))
  have hnn : 0 ≤ᵐ[volume] f := off.mono fun x hx => (hpos x hx).le
  rw [mass,setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnn) hi]
  have he : Function.support f =ᵐ[volume] Set.univ := by
    filter_upwards [off] with x hx
    exact iff_of_true (hpos x hx).ne' (Set.mem_univ x)
  rw [measure_congr (he.inter (.rfl : Metric.closedBall (0 : Point 2) (2*ε) =ᵐ[volume]
    Metric.closedBall 0 (2*ε))),Set.univ_inter]
  exact Metric.measure_closedBall_pos volume _ (by positivity)

theorem mass_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q)) (hε : 0 < ε) :
    0 < mass Q ε ∧ Tendsto (fun i =>
      (mesh (n i)).val^3 * ((probeUnit ν S p (mesh (n i))).val^2 *
        boxSum ν (2 * ⌊(n i:ℝ)*ε⌋₊))) atTop (𝓝 (mass Q ε)) := by
  let F (i : ℕ) := charge ν (probeUnit ν S p) ε (n i)
  let U := Metric.closedBall (0 : Point 2) (2*ε)
  let g := U.indicator (fun x => 2 * line Q (Interaction.radius x))
  have hm (i) : AEStronglyMeasurable (F i) :=
    (clipped_integral ν (probeUnit ν S p) (mesh (n i)) (2 * ⌊(n i:ℝ)*ε⌋₊)).1.aestronglyMeasurable
  obtain ⟨B,hB,hb⟩ := dominated hν hS hp hn hl hε
  have hlim : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 (g x)) := by
    filter_upwards [off,avoid (2*ε)] with x hx ha
    exact charge_limit hν hS hp hn hl hε hx ha
  have hi : Integrable g := by
    refine hB.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hlim) ?_
    have he : ∀ᵐ x, ∀ᶠ i in atTop, ‖F i x‖ ≤ B x := by
      obtain ⟨k,hk⟩ := eventually_atTop.mp hb
      filter_upwards [ae_all_iff.mpr (fun j => hk (j+k) (Nat.le_add_left _ _))] with x hx
      filter_upwards [eventually_ge_atTop k] with i hi'
      simpa only [Nat.sub_add_cancel hi'] using hx (i-k)
    filter_upwards [he,hlim] with x hx h
    exact le_of_tendsto h.norm hx
  refine ⟨positive hν hS hp hn hl hε ((integrable_indicator_iff measurableSet_closedBall).mp hi),?_⟩
  have ht := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall hm) hb hB hlim
  rw [mass,← integral_indicator measurableSet_closedBall]
  exact ht.congr fun i => (clipped_integral ν _ _ _).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
