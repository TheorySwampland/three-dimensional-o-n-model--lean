module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of the spherical derivative on the cap
interval. Its normalized value has the flat pressure limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Critical Critical.Interaction Filter Real Set NonGaussian MeasureTheory
open Loop.Source (strength)
open Sphere (profile freeEnergy)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {m T : ι → ℝ} {a : ℝ}

theorem bounded (hm : Tendsto m l atTop) (hT : Tendsto T l (𝓝 a)) : Order l m 0 T := by
  refine ⟨|a|+1,by positivity,?_⟩
  filter_upwards [hm.eventually_ge_atTop 1,hT.abs.eventually_lt_const (lt_add_one |a|)]
    with i hi hh
  exact ⟨hi,by rw [rpow_zero,mul_one]; exact hh.le⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))

include hc in
theorem pressure (hm : Tendsto m l atTop)
    (ht : Tendsto T l atTop) (hT : Order l m (3-Δ) T) :
    Order l m Δ (fun i => Band.pressure u₀ (T i)) := by
  have hΔ := (Sphere.calibrate hν hS hp hQ hd).1
  let d := 3-Δ
  have h : 0 < d := by unfold d; linarith only [hΔ.2]
  have hh : 0 ≤ 3*(1/d)-1 := by
    rw [sub_nonneg,← mul_div_assoc,mul_one,le_div_iff₀ h]
    unfold d
    linarith only [hΔ.1]
  have hk : (3-Δ)*(3*(1/d)-1)+0 = Δ := by
    change d*(3*(1/d)-1)+0 = Δ
    rw [mul_sub,mul_left_comm d 3,mul_one_div_cancel h.ne',mul_one]
    unfold d
    ring
  have hl : Tendsto (fun i => T i ^ (-2*(1/d))) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [neg_mul]
      exact (tendsto_rpow_neg_atTop (show 0 < 2*(1/d) by positivity)).comp ht
    exact (ht.eventually_gt_atTop 0).mono fun i hi => rpow_pos_of_pos hi _
  have hb := bounded hm
    ((((Sphere.Probe.profile_flat_limit hν hS hp hQ hd hc).comp hl).const_mul
      (2*π^2/d)).div_const (2*π^2))
  have hg := (hT.rpow hh (ht.eventually_ge_atTop 0)).mul hb
  rw [hk] at hg
  refine hg.mono ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  change |(|deriv (freeEnergy hν hS hp hQ hd) (T i) / (2*π^2)|)| ≤ _
  rw [(Sphere.freeEnergy_profile hν hS hp hQ hd hi).deriv,abs_abs,mul_div_assoc]
  exact le_rfl

include hc in
theorem parameters (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hm : Tendsto m l atTop)
    (hl : ∀ᶠ i in l, a * m i ^ (3-Δ) ≤ T i) (ha : 0 < a)
    (hT : Order l m (3-Δ) T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      let s := m i ^ narrow
      let r := m i ^ probe
      let L := m i ^ moment
      let t := m i ^ tolerance
      1 ≤ T i ∧ 0 < s ∧ s ≤ 1/4 ∧
      Flux.Ready Δ (T i) (4*s) (Rim.odd Δ (T i) s) (Rim.even Δ (T i) s) r L t ∧
      Rim.error Δ (T i) s (Band.pressure u₀ (T i)) (Band.pressure u₀ (2*T i)) r L t ≤
        C * m i ^ (-(1/1000:ℝ)) := by
  have hs := radius hm narrow
  have hh : ∀ᶠ i in l, 0 < m i ^ narrow :=
    (hm.eventually_gt_atTop 0).mono fun i hi => rpow_pos_of_pos hi _
  have ht : Tendsto T l atTop := tendsto_atTop_mono' l hl
    (((tendsto_rpow_atTop (show 0 < 3-Δ by linarith only [hΔ.2])).comp hm).const_mul_atTop ha)
  have h₁ := pressure hν hS hp hQ hd hc hm ht hT
  have h₂ := pressure hν hS hp hQ hd hc hm (ht.const_mul_atTop two_pos) (hT.left 2)
  obtain ⟨C,hC,hb⟩ := Order.expenses hm hΔ hT hs (hh.mono fun _ hi => hi.le) h₁ h₂
  have hr := ready hm hΔ hT hs hh hl ha
  refine ⟨C,hC,?_⟩
  filter_upwards [hr,hb,ht.eventually_ge_atTop 1,hh,
    (hs.small hm (by norm_num [narrow])).eventually_le_const (by norm_num : (0:ℝ) < 1/4)]
    with i hi hi' h₃ h₄ h₅ using ⟨h₃,h₄,h₅,hi,(le_abs_self _).trans hi'.2⟩

include hc in
theorem uniform (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T in atTop, ∀ θ ∈ interval,
      let m := T^(1/(3-Δ))
      let U := strength (1/(3-Δ)) T θ
      let s := Near.width Δ T
      let r := m ^ probe
      let L := m ^ moment
      let t := m ^ tolerance
      1 ≤ U ∧ 0 < s ∧ s ≤ 1/4 ∧
      Flux.Ready Δ U (4*s) (Rim.odd Δ U s) (Rim.even Δ U s) r L t ∧
      Rim.error Δ U s (Band.pressure u₀ U) (Band.pressure u₀ (2*U)) r L t ≤ e T := by
  have h : 0 < 3-Δ := by linarith only [hΔ.2]
  let f := fun T : ℝ => T^(1/(3-Δ))
  let l := (atTop : Filter ℝ) ×ˢ (principal interval)
  let m := fun i : ℝ × ℝ => f i.1
  let U := fun i : ℝ × ℝ => strength (1/(3-Δ)) i.1 i.2
  have hf := tendsto_rpow_atTop (one_div_pos.mpr h)
  have hm : Tendsto m l atTop := hf.comp tendsto_fst
  obtain ⟨κ,a,_,ha,hb⟩ := Near.range (sub_pos.mp h)
  have hx : ∀ᶠ i in l, a * m i ^ (3-Δ) ≤ U i ∧ |U i| ≤ 1 * m i ^ (3-Δ) := by
    refine eventually_prod_principal_iff.mpr ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    intro θ hθ
    obtain ⟨hl,hr⟩ := (hb θ hθ).2 T hT
    have he : (f T)^(3-Δ) = T := by
      unfold f
      rw [← rpow_mul hT.le,one_div_mul_cancel h.ne',rpow_one]
    change a * (f T)^(3-Δ) ≤ _ ∧ |strength _ T θ| ≤ 1 * (f T)^(3-Δ)
    rw [he,one_mul,abs_of_pos ((mul_pos ha hT).trans_le hl)]
    exact ⟨hl,hr⟩
  have hu : Order l m (3-Δ) U :=
    ⟨1,one_pos,((hm.eventually_ge_atTop 1).and (hx.mono fun _ hi => hi.2))⟩
  obtain ⟨C,_,hC⟩ := parameters hν hS hp hQ hd hc hΔ hm (hx.mono fun _ hi => hi.1) ha hu
  have ht := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/1000 by norm_num)).comp hf).const_mul C
  rw [mul_zero] at ht
  exact ⟨fun T => C * f T ^ (-(1/1000:ℝ)),ht,eventually_prod_principal_iff.mp hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
