module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap

/-! The limiting jet is the exact projection of a finite-width
state onto the energy band up to its degree. A strict gap therefore
gives a quantitative rate independent of the initial state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ a r q t : ℝ} {u : ℝ → Space G Δ}
    {v : Space G Δ}

theorem Propagates.orthogonal (h : Propagates G Δ a r u)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Mode G Δ a v) (hl : Tendsto u (𝓝[>] 0) (𝓝 v)) :
    u r - v ∈ (Band G Δ a)ᗮ := by
  intro y hy
  have he : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝[>] (0:ℝ)) :=
    (tendsto_width h.positive).congr fun _ => mul_comm _ _
  have hh := ((hl.comp he).sub_const v).norm.const_mul ‖y‖
  rw [sub_self,norm_zero,mul_zero] at hh
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds zero_lt_one)] with t ht ht'
  have hp : UnitRadius t := ⟨ht,ht'.le⟩
  have hw : t ^ (-a) • flow G Δ t (u r - v) = u (t*r) - v := by
    rw [map_sub, smul_sub, hv t hp, smul_smul, ← Real.rpow_add hp.1,
      neg_add_cancel, Real.rpow_zero, one_smul, ← h.scale t hp]
  change _ ≤ ‖y‖ * ‖u (t * r) - v‖
  rw [← hw, norm_smul_of_nonneg (Real.rpow_nonneg hp.1.le _), ← mul_assoc]
  exact band_estimate hc hb hy hp _

theorem Propagates.rate (h : Propagates G Δ a r u)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Mode G Δ a v) (hl : Tendsto u (𝓝[>] 0) (𝓝 v))
    (hq : 0 ≤ q) (hgap : Band G Δ q = Band G Δ a)
    (ht : 0 < t) (ht' : t ≤ r) :
    ‖u t - v‖ ≤ (t/r) ^ (q-a) * ‖u r - v‖ := by
  have hu : UnitRadius (t/r) := ⟨div_pos ht h.positive, (div_le_one h.positive).mpr ht'⟩
  have he := Window.error hc hb hu hq hv (w := u r)
    (by rw [hgap]; exact h.orthogonal hc hb hv hl)
  rwa [← h.scale _ hu, div_mul_cancel₀ _ h.positive.ne'] at he

open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem jet_rate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A : Tensor) (B : ℝ) (I : List (Fin 3)), I.length = n →
      ∀ {q r t : ℝ}, 0 < q → 0 < r → q*r < 1 → 0 < t → t ≤ r →
        let v := jetState (magneticExtension K) Δ B A I
        let f := probe (magneticExtension K) Δ B A I q
        ‖f t - v‖ ≤ (t/r) ^ ε * ‖f r - v‖ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l p _ => congrFun (magneticExtension_spin K n l) p) hc
  obtain ⟨d,hd,_,hg⟩ := band_gap hc hb (lt_add_one (3+(n:ℝ)))
    (Fixed.Construction.Visible.Volume.finite hν hS h ht _)
  refine ⟨d - (3+n), sub_pos.mpr hd, ?_⟩
  intro A B I hI q r t hq hr hqr h₁ h₂
  subst n
  exact (probe_propagates hν hS h B A I hq hr hqr).rate hc hb (jet_mode hν hS h B A I)
    (probe_tendsto hν hS h B A I hq) (le_trans (by positivity) hd.le) hg h₁ h₂

theorem splitState_low (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor)
    (hr : 0 < r) (hr' : r < 1)
    {w : Space (magneticExtension K) Δ} (hw : w ∈ Band (magneticExtension K) Δ 3) :
    ⟪w,Shear.splitState (magneticExtension K) Δ B r A⟫ =
      ⟪w,Shear.stressState (magneticExtension K) Δ B A⟫ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l p _ => congrFun (magneticExtension_spin K n l) p) hc
  have hq : 1*r < 1 := by simpa using hr'
  have hl := probe_tendsto hν hS h B A [] one_pos
  rw [jet_nil_eq hν hS h] at hl
  have he := (probe_nil_propagates hν hS h B A one_pos hr hq).orthogonal hc hb
    (stress_mode hν hS h B A) hl w hw
  rwa [inner_sub_right, sub_eq_zero, probe_nil _ _ _ _ one_pos hr hq, one_mul] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
