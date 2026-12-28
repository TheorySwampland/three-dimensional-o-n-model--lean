module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Detection

/-!
# Recovering calibration from the special conformal action

A pair at e and 2e detects the special conformal generator in the first
coordinate at its first leg. Its normalized infinitesimal response is
four times the dimension. Thus even one special conformal measurement
can test the common normalization of all local charges.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single

open Critical Scaling NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory QFTInfra.Field.CorrelationFunction
open StressTensor.Charge (e e_ne)
open Fixed.Gap
open Shear.Single (ordered)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B D : ℝ}
    {n : ℕ} {y : Config 2 n} {i : Fin n} {g : RealTest}

theorem localFlux_of_shear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 D)) (B : ℝ)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (a : Fin 3) (hg : Captures g y i) :
    Visitor.localFlux (Visitor.pure K Δ B) l y g a =
      D / B * Visitor.legAction Δ (K n l) y i a := by
  rw [localFlux_eq (fields hν hS h (conserved hν hS h B)) l hy,
    localCharge_of_shear hν hS h hl B l hy (special_smooth a) (Killing.special a)
      hg.smooth hg.compact hg.local_eq]
  simp [ite_mul, localAction_special]

def legPoints : Config 2 2 := ![e,(2:ℝ) • e]

theorem legPoints_distinct : Function.Injective legPoints := by
  refine Matrix.injective_pair_iff_ne.mpr ?_
  rw [two_smul]
  exact fun he => e_ne (add_left_cancel (show e + e = e + 0 by rw [← he, add_zero]))

theorem legPoints_far (j : Fin 2) (hj : j ≠ 0) :
    1/2 < radius (legPoints j - e) := by
  have he : j = 1 := by omega
  rw [he]
  change 1/2 < radius ((2:ℝ) • e - e)
  rw [two_smul,add_sub_cancel_right,Pole.unit_radius]
  norm_num

theorem legPoints_action (hk : UnitTwoPoint K Δ) (hs : MagneticSmooth K) :
    Visitor.legAction Δ (K 2 (Pole.colors 0 0)) legPoints 0 0 = 4 * Δ := by
  let F := K 2 (Pole.colors 0 0)
  let u : Config 2 2 := Pi.single 0 e
  let γ := fun t : ℝ => legPoints + t • u
  have hγ : HasDerivAt γ u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add legPoints
  have h₀ : γ 0 = legPoints := by simp [γ]
  have hv (t : ℝ) (ht : t < 1) : F (γ t) = (1-t)^(-2*Δ) := by
    have ha : γ t = ![e+t • e,(2:ℝ) • e] := by
      funext j
      fin_cases j
      · change e + t • u 0 = e + t • e
        simp [u]
      · change (2:ℝ) • e + t • u 1 = (2:ℝ) • e
        simp [u]
    have he : e+t • e - (2:ℝ) • e = -((1-t) • e) := by module
    have hd : e+t • e ≠ (2:ℝ) • e :=
      sub_ne_zero.mp (he.trans_ne (neg_ne_zero.mpr (smul_ne_zero (sub_pos.mpr ht).ne' e_ne)))
    rw [ha]
    unfold F Pole.colors
    erw [hk 0 0 _ _ hd, ite_eq_left rfl, Geometry.interaction_radius,
      he, Geometry.radius_neg, Geometry.radius_smul (sub_pos.mpr ht).le,
      Pole.unit_radius, mul_one]
  have hf : HasFDerivAt F (fderiv ℝ F legPoints) (γ 0) := by
    rw [h₀]
    exact ((hs _ _ _ legPoints_distinct).differentiableAt (by simp)).hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ => (1-t)^(-2*Δ)) (2*Δ) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_sub 1).rpow_const
      (p := -2*Δ) (Or.inl (by norm_num))
  have hu : fderiv ℝ F legPoints u = 2*Δ := by
    refine (hf.comp_hasDerivAt 0 hγ).unique (hr.congr_of_eventuallyEq ?_)
    filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht using hv t ht
  have hs₀ : specialField (legPoints 0) 0 = e := by
    change specialField e 0 = e
    rw [specialField, Pole.unit_radius]
    funext j
    fin_cases j <;> norm_num [e,axis,Pi.single_apply]
  have hm : F legPoints = 1 := by simpa only [h₀,sub_zero,Real.one_rpow] using hv 0 zero_lt_one
  change Visitor.legAction Δ F legPoints 0 0 = 4 * Δ
  rw [Visitor.legAction, hs₀, hu, hm, show legPoints 0 0 = 1 from rfl]
  ring

theorem legPoints_test :
    ∃ g : RealTest, Visitor.Inside g e (1/2) ∧ (∀ᶠ x in 𝓝 e, g x = 1) := by
  have hc : Captures (bell 4 e) legPoints 0 := by
    refine captures_bell (y := legPoints) (i := 0) (k := 4) fun j hj => ?_
    exact lt_trans (by norm_num [width] : 2 * width 4 < 1/2) (legPoints_far j hj)
  refine ⟨hc.compact.toSchwartzMap hc.smooth, ?_, ?_⟩
  · have ht : Continuous (fun x : Point 2 => radius (x-e)) :=
      Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
    have hb : tsupport (bell 4 e) ⊆ {x | radius (x-e) ≤ 2 * width 4} := by
      refine closure_minimal ?_ (isClosed_le ht continuous_const)
      intro x hx
      exact le_of_not_gt fun h => hx (by
        rw [bell,gate,radialCut_one_of_le (by rw [← width_size]; exact h.le),sub_self])
    exact fun x hx => lt_of_le_of_lt (hb hx) (by norm_num [width] : 2 * width 4 < 1/2)
  · change bell 4 e =ᶠ[𝓝 (legPoints 0)] fun _ => 1
    simpa only [ite_true] using hc.local_eq 0

theorem legFlux (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 D)) (B : ℝ)
    (hg : Visitor.Inside g e (1/2)) (he : ∀ᶠ x in 𝓝 e, g x = 1) :
    Visitor.localFlux (Visitor.pure K Δ B) (Pole.colors 0 0) legPoints g 0 =
      D / B * (4 * Δ) := by
  have hs : MagneticSmooth K := fun n l y hy => (h.analytic n l y hy).contDiffAt
  rw [localFlux_of_shear hν hS h hl B _ legPoints_distinct _
    (captures_test (i := 0) (y := legPoints) hg he legPoints_far), legPoints_action h.normalization hs]

theorem legLaw_iff_localLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Visitor.LegLaw Δ K (Visitor.pure K Δ B) ↔ LocalLaw (ordered K Δ B) K Δ := by
  refine ⟨fun ha => ?_,fun hb => hb.leg (fields hν hS h (conserved hν hS h B))⟩
  obtain ⟨g,hg,he⟩ := legPoints_test
  have hs : MagneticSmooth K := fun n l y hy => (h.analytic n l y hy).contDiffAt
  have hm := ha (Pole.colors 0 0) legPoints legPoints_distinct 0 0 g e (1/2)
    one_half_pos hg he legPoints_far
  have hl := Shear.square_tendsto hν hS h
  rw [legFlux hν hS h hl B hg he, legPoints_action h.normalization hs] at hm
  rw [localLaw_iff_pairDilation hν hS h, pairDilation_of_shear hν hS h hl]
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
