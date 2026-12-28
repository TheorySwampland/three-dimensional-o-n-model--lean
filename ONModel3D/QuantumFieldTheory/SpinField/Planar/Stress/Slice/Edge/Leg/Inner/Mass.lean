module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Uniform

/-! # Uniform square control in the recentered coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

variable {U : ℝ}

theorem moving_sub (hd : 0 ≤ d) (k : Fin n) {t : Spacing} (ht : t.val ≤ 1) :
    moving k t R d ⊆ region (centered R d k) ((d+1)*t.val) k := by
  intro Y hY
  have he : ‖Y 0 - Fin.tail Y k‖ ≤ t.val*d := (Collision.norm_le_radius _).trans hY.2
  refine ⟨⟨hY.1, he.trans (mul_le_of_le_one_left hd ht)⟩, ?_⟩
  rw [norm_sub_rev, mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right one_pos.le) t.property.le)

theorem moving_mass (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hA : IsWindow A) (hb : Support f A R U) (hd : 0 ≤ d) (k : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Spacing), t.val ≤ 1 →
      ∀ l b j s i, let F := word K Δ t f A k l b j s i
      let E := moving k t (R+d) d
      IntegrableOn F E ∧ IntegrableOn (fun Y => F Y ^ 2) E ∧
        (∫ Y in E, F Y^2) ≤ C * t.val^3 := by
  let L := centered (R+d) d k
  have hL : IsCompact L := compact_centered (add_nonneg hb.radius_pos.le hd) hd k
  have hp : 0 < 4*Δ := by linarith only [h.lower]
  have hp' : 4*Δ < 3 := by linarith only [h.upper]
  obtain ⟨D,hD,hc⟩ := density_ball hp hp' hL
  let P := ((U * count (n+2) 1)^2 * (4 * ((n+3:ℕ):ℝ)^n))
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨P * D * (d+1)^3, by positivity, ?_⟩
  intro t ht l b j s i F E
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  let B := region L ((d+1)*t.val) k
  have hE : E ⊆ B := moving_sub hd k ht
  have hB : B ⊆ L := region_sub _ _ _
  have hM : AEStronglyMeasurable F volume := word_measurable h.moments h.primary t hA k l b j s i
  have hi : IntegrableOn (fun Y => t.val^(4*Δ) * density (4*Δ) v Y) B :=
    ((density_integrable hp hp' hL v).mono_set hB).const_mul _
  have hs : ∀ᵐ Y ∂volume.restrict E, F Y ^ 2 ≤ P * (t.val^(4*Δ) * density (4*Δ) v Y) :=
    ae_restrict_of_ae (word_sq hν hS h t hb k l b j s i)
  have hi' := (hi.mono_set hE).const_mul P
  have hsq : IntegrableOn (fun Y => F Y^2) E := by
    refine hi'.mono' ((show Continuous (fun x : ℝ => x^2) by fun_prop).comp_aestronglyMeasurable
      hM.restrict) ?_
    filter_upwards [hs] with Y hy
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hf : IntegrableOn F E := by
    have he : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono (hE.trans hB)) hL.measure_lt_top).ne
    have h₁ : IntegrableOn (fun _ => (1:ℝ)) E := integrableOn_const he
    refine (h₁.add hsq).mono' hM.restrict (ae_of_all _ fun Y => ?_)
    rw [Real.norm_eq_abs]
    change |F Y| ≤ 1 + F Y^2
    linarith only [sq_nonneg (|F Y| - 1), sq_abs (F Y), abs_nonneg (F Y)]
  refine ⟨hf, hsq, (integral_mono_ae hsq hi' hs).trans ?_⟩
  rw [integral_const_mul]
  have hu := integral_mono_measure (Measure.restrict_mono hE le_rfl)
    (ae_of_all _ fun Y => mul_nonneg (Real.rpow_nonneg t.property.le (4*Δ))
      (density_nonneg (4*Δ) v Y)) hi
  have hr : t.val ≤ (d+1)*t.val := le_mul_of_one_le_left t.property.le (by linarith)
  refine (mul_le_mul_of_nonneg_left (hu.trans (hc t ht _ hr j s k)) hP).trans_eq ?_
  ring

theorem square_chart (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hA : IsWindow A) (hb : Support f A R U) (hd : 0 ≤ d) (k : Fin n)
    (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (j : Fin 3) (s : Bool) (i : Fin 2) :
    Square (window n (R+d) d) fun t q => word K Δ t f A k l b j s i (chart k t j s q) := by
  obtain ⟨C,hC,hbound⟩ := moving_mass hν hS h hA hb hd k
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_le_atBot (⟨1,one_pos⟩ : Spacing)] with t ht
  obtain ⟨hi,hii,hu⟩ := hbound t ht l b j s i
  refine ⟨(transfer hi j s).1,(transfer hii j s).1,(transfer hii j s).2.trans_le ?_⟩
  rw [inv_mul_le_iff₀ (pow_pos t.property 3), mul_comm]
  exact hu


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
