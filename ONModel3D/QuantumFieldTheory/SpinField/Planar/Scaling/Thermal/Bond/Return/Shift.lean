module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dilation

/-! Dyadic shifts of a realizing sequence have the same limiting law
whenever that law scales. The shifted ultrafilter itself need not
return to the initial one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Harmonic.Magnetic (mesh vanishing)
open FirstZero.Return (Tail)
open FirstZero.Orbit (Snapshot change lawAt list)
open Equator.Orbit (moving_limit gain_eq_rpow act_eq_of_scales)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {z : UnitFn} {Δ : ℝ} {u v : ℕ → ℕ} {U V : Tail} {P N : List (Point 2)}

theorem snapshot (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (mesh (u i))) Q)
    (hU : (U.val : Filter ℕ) ≤ map u atTop) (c : Spacing) :
    Snapshot ν S (adjust c (probeUnit ν S f)) (change c Q) U := by
  have hQ : Q ∈ clusterLaws ν S f := ⟨_,vanishing hu,hl.1⟩
  have hm : change c Q ∈ FirstZero.Orbit.cluster ν S f c := ⟨Q,hQ,rfl⟩
  have ht := FirstZero.Orbit.change_limit hS (a := mesh ∘ u) hl c
  refine ⟨⟨hν,?_⟩,hS,?_,FirstZero.Orbit.reconstruct hν hS hf hm,
    FirstZero.Orbit.regular_cluster hν hS hf hm⟩
  · intro t ht
    obtain ⟨C,hC,hb⟩ := (Equator.Magnetic.probe_separated hν hS hf).apart t ht
    refine ⟨c.val^2*C,mul_pos (sq_pos_of_pos c.property) hC,?_⟩
    filter_upwards [hb] with a ha x hx
    simp only [adjust,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha x hx) (sq_nonneg _)
  refine ⟨Tendsto.mono_left (tendsto_map'_iff.mpr ht.1) hU,fun n w =>
    ⟨(ht.2 n w).1,fun i => (FirstZero.law_regular hν hS _ (mesh i)).products n w,
      Tendsto.mono_left (tendsto_map'_iff.mpr (ht.2 n w).2.2) hU⟩⟩

/-- The same field gives the same separated list on either tail. -/
theorem list_eq_of_snapshot (hU : Snapshot ν S z Q U) (hV : Snapshot ν S z Q V)
    (hi : (P ++ N).Nodup) : list U ν z P N = list V ν z P N := by
  have hinj := Spot.injective_iff.mpr hi
  have hh (W : Tail) (hw : Snapshot ν S z Q W) :=
    FirstZero.Orbit.tendsto_moment_of_concentrates_on hw hinj
      (fun i => Split.bump_concentrates (P.get i)) (fun i => Split.bump_concentrates (N.get i))
  exact Complex.ofReal_injective (tendsto_nhds_unique (hh U hU) (hh V hV))

theorem shifted_list (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (mesh (u i))) Q)
    (hs : Scales Q Δ) (hU : (U.val : Filter ℕ) ≤ map u atTop) (c r : Spacing)
    (hm : V.val = U.val.map v)
    (he : ∀ᶠ n in (U.val : Filter ℕ), Dilation.mesh r (mesh (v n)) = mesh n)
    (hi : (P ++ N).Nodup) :
    list U ν (adjust c (probeUnit ν S f)) (P.map (r.val • ·)) (N.map (r.val • ·)) =
      (r.val ^ (-Δ))^(P.length + N.length) * list U ν (adjust c (probeUnit ν S f)) P N := by
  let z := adjust c (probeUnit ν S f)
  let s : Spacing := ⟨r.val⁻¹,inv_pos.mpr r.property⟩
  have hQ : Q ∈ clusterLaws ν S f := ⟨_,vanishing hu,hl.1⟩
  have ha : Vanishing (mesh ∘ u) := vanishing hu
  have hb : Vanishing (Dilation.mesh s ∘ mesh ∘ u) := by
    simpa only [Vanishing,Dilation.mesh,Function.comp_def,mul_zero] using ha.const_mul s.val
  have ht := moving_limit hν hS hf ha hl.1 (tendsto_const_nhds (x := s))
  rw [act_eq_of_scales hν hS hf hQ hs] at ht
  have ht' := FirstZero.Orbit.change_limit (a := Dilation.mesh s ∘ mesh ∘ u) hS ht c
  have hratio := Equator.Magnetic.ratio hν hS hf ha hl.1 hb s.property
    (tendsto_const_nhds.congr fun i =>
      (mul_div_cancel_right₀ s.val (mesh (u i)).property.ne').symm)
  rw [gain_eq_rpow hν hS hf hQ hs,show s.val = r.val⁻¹ from rfl,
    Real.inv_rpow r.property.le,← Real.rpow_neg r.property.le] at hratio
  have he' : ∀ᶠ n in (U.val : Filter ℕ), Dilation.mesh s (mesh n) = mesh (v n) := by
    filter_upwards [he] with n hn
    rw [← hn]
    exact Subtype.ext (inv_mul_cancel_left₀ r.property.ne' _)
  have hz : Tendsto (fun n => (z (mesh n)).val / (z (mesh (v n))).val)
      (U.val : Filter ℕ) (𝓝 (r.val ^ (-Δ))) := by
    have hx : Tendsto (fun n => (probeUnit ν S f (mesh n)).val /
        (probeUnit ν S f (Dilation.mesh s (mesh n))).val) (map u atTop)
        (𝓝 (r.val ^ (-Δ))) := tendsto_map'_iff.mpr hratio
    refine (hx.mono_left hU).congr' ?_
    filter_upwards [he'] with n hn
    simp only [hn,z,adjust,mul_div_mul_left _ _ c.property.ne']
  have h₁ := snapshot hν hS hf hu hl hU c
  have h₂ : Snapshot ν S z (change c Q) V := by
    refine ⟨h₁.toSeparatedBound,hS,?_,h₁.reconstructs,h₁.regular⟩
    rw [hm, Ultrafilter.coe_map]
    refine ⟨tendsto_map'_iff.mpr ?_,fun n w => ⟨(ht'.2 n w).1,(h₁.limit.2 n w).2.1,
      tendsto_map'_iff.mpr ?_⟩⟩
    · have hx : Tendsto (fun n => law ν S z (Dilation.mesh s (mesh n))) (map u atTop)
          (𝓝 (change c Q)) := tendsto_map'_iff.mpr ht'.1
      exact (hx.mono_left hU).congr' (he'.mono fun n hn => congrArg (law ν S z) hn)
    have hx : Tendsto (fun i => mixedMoment (law ν S z (Dilation.mesh s (mesh i))) w)
        (map u atTop) (𝓝 (mixedMoment (change c Q) w)) :=
      tendsto_map'_iff.mpr (ht'.2 n w).2.2
    exact (hx.mono_left hU).congr' (he'.mono fun i hi =>
      congrArg (fun a => mixedMoment (law ν S z a) w) hi)
  rw [FirstZero.Orbit.list_scale h₁ r hm he (Real.rpow_pos_of_pos r.property _) hz hi,
    list_eq_of_snapshot h₂ h₁ hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
