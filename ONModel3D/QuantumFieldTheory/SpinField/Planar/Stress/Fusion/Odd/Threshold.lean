module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap

/-!
# Strong decay at a spectral threshold

Lower bounds for the flow extend from the backward-orbit band to
its closure, so the invariant-subspace criterion gives closedness.
Continuity of the band from the right now approximates every vector
in its complement by vectors with a strictly larger decay exponent.
The approximation uses no finite-dimensionality assumption.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Stress.Geometry Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

namespace Threshold

variable {G : ScalarStressKernel 2 (Fin 2)} {p q s : ℝ} {x : Space G Δ}

theorem closure_band (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) : (Band G Δ p).topologicalClosure = Band G Δ p := by
  let E := Band G Δ p
  have hr : UnitRadius (1/2 : ℝ) := ⟨by norm_num,by norm_num⟩
  refine le_antisymm (Multiple.Expansion.into_band hc hb E.isClosed_topologicalClosure ?_
    hr (by norm_num) hp ?_) E.le_topologicalClosure
  · intro t ht
    exact fun _ hx => (flow G Δ t).continuous.closure_preimage_subset _
      (closure_mono (show (E : Set (Space G Δ)) ⊆ flow G Δ t ⁻¹' E from
        fun _ hy => band_invariant hc hb ht p _ hy) hx)
  refine fun _ hx => closure_minimal (s := (E : Set (Space G Δ)))
    (t := {x | (1/2:ℝ)^p * ‖x‖ ≤ ‖flow G Δ (1/2) x‖}) ?_
    (isClosed_le (continuous_const.mul continuous_norm)
      (flow G Δ (1/2)).continuous.norm) hx
  intro u hu
  change (1/2:ℝ)^p * ‖u‖ ≤ ‖flow G Δ (1/2) u‖
  by_cases he : u = 0
  · simp [he]
  have he' := band_estimate hc hb hu hr u
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq,
    Real.rpow_neg hr.1.le,mul_assoc] at he'
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hr.1 _)).mp
    (le_of_mul_le_mul_left he' (norm_pos_iff.mpr he))

theorem closed_band (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) : IsClosed (Band G Δ p : Set (Space G Δ)) := by
  rw [← closure_band hc hb hp]
  exact Submodule.isClosed_topologicalClosure _

theorem approximate (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (hx : x ∈ (Band G Δ p)ᗮ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, p < q ∧ ∃ y ∈ (Band G Δ q)ᗮ, ‖x-y‖ < ε := by
  let E (q : Set.Ioi p) := (Band G Δ q.val)ᗮ
  have hd : Directed (· ≤ ·) E := by
    intro a b
    exact ⟨⟨min a.val b.val,lt_min a.2 b.2⟩,
      Submodule.orthogonal_le (band_mono (min_le_left ..)),
      Submodule.orthogonal_le (band_mono (min_le_right ..))⟩
  have hi : (⨆ q, E q)ᗮ ≤ Band G Δ p := by
    intro v hv
    apply band_closed_right hc hb
    filter_upwards [self_mem_nhdsWithin] with q hq
    change p < q at hq
    have hu : v ∈ (Band G Δ q)ᗮᗮ :=
      Submodule.orthogonal_le (le_iSup E ⟨q,hq⟩) hv
    rwa [Submodule.orthogonal_orthogonal_eq_closure,closure_band hc hb (hp.trans hq.le)] at hu
  have hh := Submodule.orthogonal_le hi hx
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hh
  have hx' : x ∈ closure (↑(iSup E) : Set (Space G Δ)) := hh
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx' ε hε
  have : Nonempty (Set.Ioi p) := ⟨⟨p+1,by change p < p+1; linarith⟩⟩
  obtain ⟨q,hq⟩ := (Submodule.mem_iSup_of_directed E hd).mp hy
  exact ⟨q,q.2,y,hq,by rwa [← dist_eq_norm]⟩

theorem scale_le (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hq : 0 ≤ q) (hs : UnitRadius s) (hx : x ∈ (Band G Δ q)ᗮ) :
    ‖(s^p)⁻¹ • flow G Δ s x‖ ≤ s^(q-p) * ‖x‖ := by
  rw [norm_smul_of_nonneg (inv_pos.mpr (Real.rpow_pos_of_pos hs.1 _)).le,
    Real.rpow_sub hs.1,div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Multiple.Expansion.orthogonal_decay hc hb hq hs hx)
    (inv_pos.mpr (Real.rpow_pos_of_pos hs.1 _)).le

theorem vanish (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (hx : x ∈ (Band G Δ p)ᗮ) :
    Tendsto (fun s : ℝ => (s^p)⁻¹ • flow G Δ s x) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨q,hq,y,hy,he⟩ := approximate hc hb hp hx (half_pos hε)
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hi.rpow_const (p := q-p) (Or.inr (sub_nonneg.mpr hq.le))).mul_const ‖y‖
  rw [Real.zero_rpow (sub_pos.mpr hq).ne',zero_mul] at ht
  filter_upwards [Layer.eventually_unit,ht.eventually (gt_mem_nhds (half_pos hε))] with s hs h
  have hm := scale_le (p := p) hc hb hp hs
    ((Band G Δ p)ᗮ.sub_mem hx (Submodule.orthogonal_le (band_mono hq.le) hy))
  rw [sub_self,Real.rpow_zero,one_mul,map_sub,smul_sub] at hm
  rw [dist_zero_right]
  exact (norm_le_norm_sub_add _ ((s^p)⁻¹ • flow G Δ s y)).trans_lt
    ((add_lt_add (hm.trans_lt he)
      ((scale_le (p := p) hc hb (hp.trans hq.le) hs hy).trans_lt h)).trans_eq
        (add_halves ε))

end Threshold

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
