module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Definition

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Detecting the lowest magnetic coefficient of a radial observable.
A bound at the dyadic radii excludes every smaller exponent in a
finite band. The magnetic simplicity theorem then detects the remaining
endpoint on one-leg tests. -/

open WardFlux
open Multiple.Expansion

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d p t : ℝ} {v w : Space G Δ}

def PowerBound (v w : Space G Δ) (d : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in atTop, |⟪v,flow G Δ (width k) w⟫_ℝ| ≤ C * (width k)^d

theorem PowerBound.sub {z : Space G Δ}
    (h : PowerBound v w d) (hz : PowerBound v z d) : PowerBound v (w-z) d := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := hz
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with k hk hk'
  rw [map_sub,inner_sub_right,add_mul]
  exact (abs_sub ..).trans (add_le_add hk hk')

theorem PowerBound.raw (h : ∀ a, PowerBound v (vector G Δ a) d) (f : Raw) :
    PowerBound v (lift G Δ f) d := by
  rw [← lin_vector,lin_combine,combine]
  choose C hC using h
  refine ⟨∑ i : f.support, |f i.val| * C i.val,?_⟩
  filter_upwards [eventually_all.mpr (fun i : f.support => hC i.val)] with k hk
  rw [map_sum,inner_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,real_inner_smul_right,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk i) (abs_nonneg _)

theorem width_valid (k : ℕ) : UnitRadius (width k) :=
  ⟨width_pos k,by simpa [WardFlux.width] using width_antitone (Nat.zero_le k)⟩

theorem PowerBound.orthogonal (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (hw : w ∈ (Band G Δ p)ᗮ) (v : Space G Δ) :
    PowerBound v w p := by
  refine ⟨‖v‖ * ‖w‖,Eventually.of_forall fun k => ?_⟩
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (orthogonal_decay hc hb hp (width_valid k) hw)
      (norm_nonneg v)).trans_eq (by ring))


theorem lift_mod_band (hf : FiniteDimensional ℝ (Band G Δ p)) (x : Space G Δ) :
    ∃ f : Raw, lift G Δ f - x ∈ (Band G Δ p)ᗮ := by
  let : CompleteSpace (Band G Δ p) := FiniteDimensional.completeSpace ℝ _
  let Q := (Band G Δ p).orthogonalProjectionOnto
  let A := LinearMap.range (Q.toLinearMap.comp (lift G Δ))
  have hs : IsClosed {u | Q u ∈ A} :=
    A.isClosed_of_finiteDimensional.preimage Q.continuous
  have hi : Q x ∈ A := (dense_lift G Δ).induction_on (p := fun u => Q u ∈ A)
    x hs (fun f => ⟨f,rfl⟩)
  obtain ⟨f,hf⟩ := hi
  refine ⟨f,Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ?_⟩
  rw [map_sub,sub_eq_zero]
  exact hf

theorem PowerBound.space (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (hf : FiniteDimensional ℝ (Band G Δ p))
    (h : ∀ a, PowerBound v (vector G Δ a) p) (x : Space G Δ) : PowerBound v x p := by
  obtain ⟨f,hw⟩ := lift_mod_band hf x
  simpa only [sub_sub_cancel] using
    (PowerBound.raw h f).sub (PowerBound.orthogonal hc hb hp hw v)

theorem PowerBound.exclude (h : PowerBound v w p) (hd : d < p)
    (hw : Eigen G Δ d w) : ⟪v,w⟫_ℝ = 0 := by
  obtain ⟨C,hC⟩ := h
  have ht : Tendsto (fun k => C * (width k)^(p-d)) atTop (𝓝 0) := by
    simpa only [id_eq,Real.zero_rpow (sub_pos.mpr hd).ne',mul_zero] using
      (width_tendsto.rpow_const (.inr (sub_nonneg.mpr hd.le))).const_mul C
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [hC] with k hk
  have hp := Real.rpow_pos_of_pos (width_pos k) d
  rw [hw _ (width_valid k),real_inner_smul_right,abs_mul,abs_of_pos hp,mul_comm] at hk
  rwa [Real.rpow_sub (width_pos k),← mul_div_assoc,le_div_iff₀ hp]

theorem PowerBound.endpoint (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (hf : FiniteDimensional ℝ (Band G Δ p))
    (h : ∀ a, PowerBound v (vector G Δ a) p) :
    ∃ z, Eigen G Δ p z ∧ v - z ∈ (Band G Δ p)ᗮ := by
  let b := modes hc hb hf
  refine ⟨∑ i, b.component v i,?_,(b.residual v).1⟩
  intro s hs
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (b.range i).2.eq_or_lt with he|hl
  · rw [b.component_flow hs,he]
  have hw : Eigen G Δ (b.degree i) (b.basis i).val := b.law i
  have he := (PowerBound.space hc hb hp hf h (b.basis i).val).exclude hl hw
  rw [Modes.component,real_inner_comm,he,zero_smul,map_zero,smul_zero]

theorem orthogonal_limit (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (hd : d < p) (hv : v ∈ (Band G Δ p)ᗮ) (w : Space G Δ) :
    Tendsto (fun t : ℝ => t^(-d) * ⟪v,flow G Δ t w⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
  have h₀ : Tendsto (fun t : ℝ => t^(p-d) * (‖v‖ * ‖w‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,Real.zero_rpow (sub_pos.mpr hd).ne',zero_mul] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).rpow_const
        (.inr (sub_nonneg.mpr hd.le))).mul_const (‖v‖ * ‖w‖)
  refine squeeze_zero_norm' ?_ h₀
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hl
  have hu : UnitRadius t := ⟨ht,hl.le⟩
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
    ← flow_symm hc hb hu,sub_eq_add_neg,Real.rpow_add hu.1]
  calc
    _ ≤ t^(-d) * (t^p * ‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right (orthogonal_decay hc hb hp hu hv) (norm_nonneg _)))
        (Real.rpow_nonneg hu.1.le _)
    _ = _ := by ring

def Short (v : Space G Δ) : Prop :=
  ∀ a : Word, Even a.length ∨ a.length = 1 → ⟪v,vector G Δ a⟫_ℝ = 0

theorem Short.endpoint {z : Space G Δ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Short v) (hz : Eigen G Δ d z)
    (hp : 0 ≤ p) (hd : d < p) (hr : v-z ∈ (Band G Δ p)ᗮ) : Short z := by
  intro a ha
  have ht := orthogonal_limit hc hb hp hd hr (vector G Δ a)
  have he : (fun t : ℝ => t^(-d) * ⟪v-z,flow G Δ t (vector G Δ a)⟫_ℝ)
      =ᶠ[𝓝[>] 0] fun _ => -⟪z,vector G Δ a⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hl
    have hu : UnitRadius t := ⟨ht,hl.le⟩
    have hu' : ⟪v,flow G Δ t (vector G Δ a)⟫_ℝ = 0 := by
      rw [← lift_raw,flow_lift hc hb hu,← lift_shrink G Δ hu,shrink_raw,map_smul,lift_raw,
        real_inner_smul_right,hv (hu.word a) ha,mul_zero]
    rw [inner_sub_left,hu',zero_sub,← flow_symm hc hb hu,hz t hu,real_inner_smul_left,
      mul_neg,← mul_assoc,← Real.rpow_add hu.1,neg_add_cancel,Real.rpow_zero,one_mul]
  exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (ht.congr' he))

open QFTInfra.Field.CorrelationFunction

theorem scale_gain {K : Kernel 2} {x : Space (magneticExtension K) Δ}
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ) (hΔ : 0 ≤ Δ) (hd : Δ < d)
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ d)) (hs : Fusion.Odd.Simple K Δ)
    (h : ∀ a, PowerBound x (vector (magneticExtension K) Δ a) Δ) (hx : Short x)
    (w : Space (magneticExtension K) Δ) :
    Tendsto (fun t : ℝ => t^(-Δ) * ⟪x,flow (magneticExtension K) Δ t w⟫_ℝ)
      (𝓝[>] 0) (𝓝 0) := by
  have hf' : FiniteDimensional ℝ (Band (magneticExtension K) Δ Δ) :=
    Submodule.finiteDimensional_of_le (band_mono hd.le)
  obtain ⟨z,hz,hr⟩ := PowerBound.endpoint hc hb hΔ hf' h
  obtain ⟨q,hq,_,he⟩ := band_gap hc hb hd hf
  rw [← he] at hr
  have hq' := hΔ.trans hq.le
  have hl := hx.endpoint hc hb hz hq' hq hr
  have h₀ := hs hz (fun a ha => hl a (.inl ha)) (fun a ha => hl a (.inr ha))
  rw [h₀,sub_zero] at hr
  exact orthogonal_limit hc hb hq' hq hr w

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
