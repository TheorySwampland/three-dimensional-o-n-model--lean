module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Packet
import Mathlib.Tactic.Linarith

/-! Bounded sine products span the retained band. A common
punctured translation first removes possible central legs without
changing any clearance. Individual legs can then move independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius


open Metric
open Mobius.Table (zoom)
open Letter.Period.Magnetic.Initial

variable (t : Kit X.F u Δ η)

theorem regular_mem (a : Fin n → Fin 2) {x : Fin n → Point 2} (hx : regular X x) :
    vector X a x ∈ generated X t := by
  by_contra h
  have hu : (generated X t).mkQ (vector X a x) ≠ 0 :=
    fun he => h (by simpa only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using he)
  obtain ⟨r,hr⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  let l := (r.comp (generated X t).mkQ).toContinuousLinearMap
  have hh : ContinuousAt (fun y => l (vector X a y)) x :=
    l.continuous.continuousAt.comp (vector_continuous X a hx)
  have hl : 1/2 < l (vector X a x) := by
    rw [show l (vector X a x) = 1 from hr]
    norm_num
  obtain ⟨B,hB⟩ := boxes X t hx (S := {y | regular X y ∧ 1/2 < l (vector X a y)})
    ((regular_near X hx).and (hh.eventually_const_lt hl))
  let f (Y : Fin n → W) := l (X.m.Q (group X B Y))
  have hz := t.vanish a (f := f) (group_tested X B l) (by
    intro e
    let z : Packet X t n := ⟨a,B,e⟩
    have hm : X.m.Q (z.mass Δ) ∈ generated X t := Submodule.subset_span ⟨⟨n,z⟩,rfl⟩
    change r ((generated X t).mkQ (X.m.Q (z.mass Δ))) = 0
    rw [show (generated X t).mkQ (X.m.Q (z.mass Δ)) = 0 by simpa using hm,map_zero])
  have he := t.lower a (f := f) (group_tested X B l) (C := 1/2) (by
    intro y hy
    unfold f
    rw [evaluation X t B a hy (hB y hy).1]
    exact (hB y hy).2.le)
  rw [hz] at he
  norm_num at he

theorem translated_regular (i : Fin X.F.ends.count) :
    ∀ᶠ z in 𝓝[≠] (0 : Point 2), regular X (fun j => z + (X.F.ends.inner i).point j) := by
  let p := X.F.ends.inner i
  have ht (j : Fin p.size) : Tendsto (fun z : Point 2 => z + p.point j) (𝓝[≠] 0)
      (𝓝 (p.point j)) := by
    have ht : Continuous (fun z : Point 2 => z + p.point j) := continuous_id.add continuous_const
    simpa only [zero_add] using (ht.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set (Point 2))ᶜ))
  have hm (j : Fin p.size) : ∀ᶠ z in 𝓝[≠] (0 : Point 2), z + p.point j ∈ Mobius.Inner 0 1 ∧
      ‖z + p.point j‖ + X.F.protect * X.F.ends.unit.val < u := by
    have hp : ‖p.point j‖ + X.F.protect * X.F.ends.unit.val < u := by
      have he := (X.c.localWord i).2.2 j
      change ‖(0:Point 2) + (1:ℝ) • p.point j‖ + X.F.protect * (X.F.ends.unit.val*1) < u at he
      simpa using he
    have hz : ∀ᶠ z in 𝓝[≠] (0:Point 2), z + p.point j ≠ 0 := by
      by_cases h : p.point j = 0
      · simp only [h,add_zero]
        exact self_mem_nhdsWithin
      exact (ht j).eventually_ne h
    have hh : R (p.point j) < 1 := (X.h.fit.low i j).trans (by norm_num)
    filter_upwards [hz,((continuous_radius.tendsto _).comp (ht j)).eventually_lt_const hh,
      ((ht j).norm.add_const (X.F.protect * X.F.ends.unit.val)).eventually_lt_const hp]
      with z hz₁ hz₂ hz₃
    exact ⟨⟨hz₁,by rw [sub_zero]; exact hz₂⟩,hz₃⟩
  filter_upwards [eventually_all.mpr hm] with z hz
  exact ⟨fun j => (hz j).1,fun j => (hz j).2,fun j k h => by
    rw [add_sub_add_left_eq_sub]
    exact X.h.fit.inner i j k h⟩

theorem translated_product (p : Flow.Pattern) (z : Point 2) :
    zoom Δ z 1 (p.product Δ X.F.ends.unit) =
      (object p.color (fun i => z + p.point i)).product Δ X.F.ends.unit := by
  simp only [zoom,Flow.Pattern.product,object,fieldAt,map_prod,map_smul,Mobius.Table.push_X,
    Real.one_rpow,map_one,one_mul,one_smul]
  rfl

theorem all_mem (y : L) : y ∈ generated X t := by
  rw [← X.m.project y,X.valid.linear.synth,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have ht := (X.m.π.continuous.tendsto _).comp
    (Graph.state_limit X.valid.geometry (Graph.translated (Δ := Δ) (X.valid.linear.inside i)))
  refine (generated X t).isClosed_of_finiteDimensional.mem_of_tendsto
    (ht.mono_left (nhdsWithin_le_nhds (s := ({0} : Set (Point 2))ᶜ))) ?_
  filter_upwards [eventually_all.mpr (translated_regular X)] with z hz
  simp only [Function.comp_apply,← X.valid.prints.inner,map_sum,map_smul,translated_product X]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (regular_mem X t (X.F.ends.inner j).color (hz j))

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
