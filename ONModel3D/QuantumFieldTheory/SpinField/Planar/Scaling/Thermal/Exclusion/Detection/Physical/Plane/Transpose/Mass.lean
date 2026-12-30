module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Transpose.Pair

/-! The shifted family has a strictly positive limiting mass for
each label. Every two different labels have zero limiting pairing,
including either order of the vacuum and a nonzero charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure)
open Delete.Exterior (Motion PointField planeSignal radius_limit)
open Axial (far conjugate)
open Primary (point)
open scoped Topology InnerProductSpace

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {δ : ℝ} {L : Filter (ℕ × ι)}
    {A : Frame P l} {d e : ℝ} {K J : Family N Axial.width}

open Wall.Separation.Patch (Opposite)

variable [CompleteSpace P.E] {G : Motion P}
    {D : Label Γ → Requirement P l N} {T : H.Family (Ratio.frame A G) D}

theorem vector_pair (G : Motion P) (H : Sector P Γ) (hδ : 0 < δ) (a b : Label Γ) :
    ⟪vector G H a δ,vector G H b δ⟫_ℝ =
      (2*δ)^(-P.bottom (H.charge a)) * ((2*δ)^(-P.bottom (H.charge b)) *
        ⟪P.ground (H.charge a),P.ground (H.charge b)⟫_ℝ) := by
  rw [vector,vector,Motion.orbit,Motion.orbit,real_inner_smul_left,real_inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left,G.dual _ hδ,
    G.product _ (inv_pos.mpr hδ) _ hδ,inv_mul_cancel₀ hδ.ne',G.identity]

variable (hr : Ready T k m) (hn : Tendsto N l atTop) (hδ : 0 < δ)
    (hm : 2*δ < far m) (hl : L ≤ atTop.curry l) (hf : Fields T)
include hr hn hδ hm hl hf

theorem transported_mass (t : ℝ) (a : Γ) :
    ∃ c > (0:ℝ), Tendsto (fun z => ((fieldMeasure (transported T k m t δ z a)).mass : ℝ))
      L (𝓝 c) := by
  by_cases ha : a = 0
  · subst a
    refine ⟨1,one_pos,?_⟩
    simp only [field_mass,(transported_zero T k m t δ _).1,(transported_zero T k m t δ _).2,
      ContinuousMap.one_apply,one_mul,integral_const,probReal_univ,one_smul]
    exact tendsto_const_nhds
  let b : Label Γ := ⟨a,ha⟩
  have he := translated_pair hr hn hδ hm hl hf t b b
  rw [vector_pair G H hδ,real_inner_self_eq_norm_sq,P.unit] at he
  simp only [field_mass]
  refine ⟨_,?_,he⟩
  unfold far
  positivity

theorem transported_mixed (t : ℝ) {a b : Γ} (h : a ≠ b) :
    Tendsto (fun z => ∫ σ, (transported T k m t δ z a).X σ *
      (transported T k m t δ z b).Y σ ∂vacuum) L (𝓝 0) := by
  by_cases ha : a = 0
  · subst a
    simp only [(transported_zero T k m t δ _).1,ContinuousMap.one_apply,one_mul]
    exact (translated_mean hr hn hδ hm hl t ⟨b,h.symm⟩).2
  by_cases hb : b = 0
  · subst b
    simp only [(transported_zero T k m t δ _).2,ContinuousMap.one_apply,mul_one]
    exact (translated_mean hr hn hδ hm hl t ⟨a,ha⟩).1
  let x : Label Γ := ⟨a,ha⟩
  let y : Label Γ := ⟨b,hb⟩
  have he := translated_pair hr hn hδ hm hl hf t x y
  have hu : H.charge y ≠ H.charge x := fun e => h (congrArg Subtype.val (H.distinct e)).symm
  rw [vector_pair G H hδ,← P.pairing (H.charge x),P.other _ _ hu,inner_zero_left,
    mul_zero,mul_zero,mul_zero] at he
  exact he

theorem transported_opposite (t : ℝ) :
    Opposite L (fun _ => 2) (fun z => height t (N z.2)) (transported T k m t δ) := by
  refine ⟨transported_zero _ _ _ _ _,transported_sides hr hn hδ hm hl t,?_,
    fun _ _ h => transported_mixed hr hn hδ hm hl hf t h⟩
  intro a
  obtain ⟨c,hc,he⟩ := transported_mass hr hn hδ hm hl hf t a
  exact ⟨_,half_pos hc,he.eventually_const_le (half_lt_self hc)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
