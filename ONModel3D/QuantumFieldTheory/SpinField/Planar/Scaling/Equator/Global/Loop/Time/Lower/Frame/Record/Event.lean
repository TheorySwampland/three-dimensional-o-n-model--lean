module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cyclic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.NoncommRing

/-! An algebra containing the restrictions to generating field events contains
the restriction to every event of the generated record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory
open Critical
open Recovery.Plane (space vacuum vacuum_ae)
open UniqueCFT.Modular (Cyclic)
open scoped symmDiff ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μ : FieldLaw 2}

/-- The operator restricts embedded magnetic vectors to the field event. -/
@[expose] def Restricts (j : space μ →ₗᵢ[ℂ] H) (S : Set (Field 2)) (X : H →L[ℂ] H) : Prop :=
  ∀ y : space μ, ∃ y' : space μ, X (j y) = j y' ∧ ⇑y'.val =ᵐ[μ.toMeasure] S.indicator ⇑y.val

variable {j : space μ →ₗᵢ[ℂ] H} {S T : Set (Field 2)} {X Y : H →L[ℂ] H} {Ω : H}

theorem Restricts.marks (h : Restricts j S X) (hj : j (vacuum μ) = Ω) : Marks j S (X Ω) := by
  obtain ⟨y,hy,hs⟩ := h (vacuum μ)
  refine ⟨y,?_,by rw [← hj,hy]⟩
  filter_upwards [hs,vacuum_ae μ] with φ h₁ h₂
  rw [h₁]
  by_cases hφ : φ ∈ S <;> simp [hφ,h₂]

theorem Restricts.compl (h : Restricts j S X) : Restricts j Sᶜ (1 - X) := by
  intro y
  obtain ⟨y',hy,hs⟩ := h y
  refine ⟨y - y',?_,?_⟩
  · change j y - X (j y) = _
    rw [hy,map_sub]
  · filter_upwards [hs,Lp.coeFn_sub y.val y'.val] with φ h₁ h₂
    change (y.val - y'.val) φ = _
    rw [h₂,Pi.sub_apply,h₁]
    by_cases hφ : φ ∈ S <;> simp [hφ]

theorem Restricts.inter (h : Restricts j S X) (h' : Restricts j T Y) :
    Restricts j (S ∩ T) (X * Y) := by
  intro y
  obtain ⟨u,hu,hs⟩ := h' y
  obtain ⟨v,hv,ht⟩ := h u
  refine ⟨v,?_,?_⟩
  · change X (Y (j y)) = _
    rw [hu,hv]
  · filter_upwards [hs,ht] with φ h₁ h₂
    rw [h₂]
    by_cases hS : φ ∈ S <;> by_cases hT : φ ∈ T <;> simp [hS,hT,h₁]

theorem Marks.congr {v : H} (h : Marks j S v) (he : S =ᵐ[μ.toMeasure] T) : Marks j T v := by
  obtain ⟨y,hy,hv⟩ := h
  exact ⟨y,hy.trans (indicator_ae_eq_of_ae_eq_set he),hv⟩

theorem Marks.eq {v w : H} (h : Marks j S v) (h' : Marks j S w) : v = w := by
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := h'
  exact congrArg j (Subtype.ext (Lp.ext (hy.trans hu.symm)))

/-- Embedded indicators are as close as the events in measure. -/
theorem Marks.close {v w : H} (h : Marks j S v) (h' : Marks j T w)
    (hS : MeasurableSet S) (hT : MeasurableSet T) {ε : ℝ} (hε : 0 < ε)
    (hd : μ.toMeasure (S ∆ T) < ENNReal.ofReal (ε^2)) : ‖v - w‖ < ε := by
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := h'
  rw [← map_sub,j.norm_map]
  change ‖y.val - u.val‖ < ε
  rw [Lp.norm_def,← ENNReal.lt_ofReal_iff_toReal_lt (Lp.eLpNorm_ne_top _)]
  have he : ⇑(y.val - u.val) =ᵐ[μ.toMeasure]
      S.indicator (fun _ => (1:ℂ)) - T.indicator (fun _ => (1:ℂ)) := by
    filter_upwards [Lp.coeFn_sub y.val u.val,hy,hu] with φ h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃,Pi.sub_apply]
  rw [eLpNorm_congr_ae he,eLpNorm_indicator_sub_indicator _ hS.nullMeasurableSet hT.nullMeasurableSet,
    eLpNorm_indicator_const (hS.symmDiff hT).nullMeasurableSet (by norm_num) (by norm_num)]
  simp only [eNorm_one,one_mul,ENNReal.toReal_ofNat]
  calc
    _ < (ENNReal.ofReal (ε^2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_lt_rpow hd (by norm_num)
    _ = ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_sq hε.le]

variable [CompleteSpace H] {A B : VonNeumannAlgebra H}

/-- The vacuum vector determines an operator commuting with a cyclic algebra. -/
theorem eq_of_vacuum (hc : Cyclic A Ω) (hX : X ∈ A.commutant) (hY : Y ∈ A.commutant)
    (h : X Ω = Y Ω) : X = Y := by
  refine sub_eq_zero.mp (Recovery.Plane.Arm.Product.vanish_of_cyclic Ω (A : Set (H →L[ℂ] H)) ?_ _ ?_ ?_)
  · exact hc
  · intro T hT
    exact VonNeumannAlgebra.mem_commutant_iff.mp (sub_mem hX hY) T hT
  · change X Ω - Y Ω = 0
    rw [h,sub_self]

/-- Events whose restriction belongs to B and commutes with A. -/
@[expose] def cuts (A B : VonNeumannAlgebra H) (j : space μ →ₗᵢ[ℂ] H) : Set (Set (Field 2)) :=
  {S | MeasurableSet S ∧ ∃ X ∈ B, X ∈ A.commutant ∧ IsSelfAdjoint X ∧ Restricts j S X}

private theorem product (hc : Cyclic A Ω) (hj : j (vacuum μ) = Ω)
    (hX : X ∈ A.commutant) (hY : Y ∈ A.commutant)
    (hS : Restricts j S X) (hT : Restricts j T Y) : X * Y = Y * X := by
  refine eq_of_vacuum hc (mul_mem hX hY) (mul_mem hY hX) ?_
  refine ((hS.inter hT).marks hj).eq ?_
  rw [inter_comm]
  exact (hT.inter hS).marks hj

theorem cuts_algebra (hc : Cyclic A Ω) (hj : j (vacuum μ) = Ω) : IsSetAlgebra (cuts A B j) := by
  have hcompl : ∀ ⦃S⦄, S ∈ cuts A B j → Sᶜ ∈ cuts A B j := by
    rintro S ⟨hS,X,hB,hA,hs,hr⟩
    exact ⟨hS.compl,1-X,sub_mem (one_mem B) hB,sub_mem (one_mem _) hA,(IsSelfAdjoint.one _).sub hs,hr.compl⟩
  have hinter : ∀ ⦃S T⦄, S ∈ cuts A B j → T ∈ cuts A B j → S ∩ T ∈ cuts A B j := by
    rintro S T ⟨hS,X,hB,hA,hs,hr⟩ ⟨hT,Y,hB',hA',hs',hr'⟩
    refine ⟨hS.inter hT,X*Y,mul_mem hB hB',mul_mem hA hA',?_,hr.inter hr'⟩
    rw [IsSelfAdjoint,star_mul,hs.star_eq,hs'.star_eq]
    exact (product hc hj hA hA' hr hr').symm
  refine ⟨⟨MeasurableSet.empty,0,zero_mem B,zero_mem _,IsSelfAdjoint.zero _,fun y => ⟨0,?_,?_⟩⟩,hcompl,?_⟩
  · rw [map_zero]
    rfl
  · filter_upwards [Lp.coeFn_zero ℂ 2 μ.toMeasure] with φ hφ
    change (0 : Lp ℂ 2 μ.toMeasure) φ = _
    rw [hφ]
    simp
  · intro S T hS hT
    rw [← compl_compl (S ∪ T),compl_union]
    exact hcompl (hinter (hcompl hS) (hcompl hT))

theorem cut_norm (hc : Cyclic A Ω) (hj : j (vacuum μ) = Ω) (hA : X ∈ A.commutant)
    (hs : IsSelfAdjoint X) (hr : Restricts j S X) : ‖X‖ ≤ 1 := by
  refine IsStarProjection.norm_le _ ⟨?_,hs⟩
  refine eq_of_vacuum hc (mul_mem hA hA) hA ?_
  refine ((hr.inter hr).marks hj).eq ?_
  rw [inter_self]
  exact hr.marks hj

/-- It is enough to realize a generating family of field events. -/
theorem mem_of_events (hc : Cyclic A Ω) (hj : j (vacuum μ) = Ω)
    (hS' : MeasurableSet[MeasurableSpace.generateFrom (cuts A B j)] S)
    (hX : X ∈ A.commutant) (hv : Marks j S (X Ω)) : X ∈ B := by
  let 𝒞 := cuts A B j
  have hle : MeasurableSpace.generateFrom 𝒞 ≤ Recovery.Plane.Footprint.ambient :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hd := @Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _
    (MeasurableSpace.generateFrom 𝒞) (μ.toMeasure.trim hle) 𝒞 _ (cuts_algebra hc hj) rfl
  refine Recovery.Plane.Arm.Orbit.mem_of_approximation (C := 1) hc hX fun ε hε => ?_
  obtain ⟨T,hT,ht⟩ := @Measure.MeasureDense.approx _ (MeasurableSpace.generateFrom 𝒞) _ _ hd
    S hS' (measure_ne_top _ _) (ε^2) (by positivity)
  have hT' : MeasurableSet[MeasurableSpace.generateFrom 𝒞] T := MeasurableSpace.measurableSet_generateFrom hT
  obtain ⟨hTm,Y,hB,hA,hs,hr⟩ := hT
  refine ⟨Y,hB,hA,cut_norm hc hj hA hs hr,hv.close (hr.marks hj) (hle _ hS') hTm hε ?_⟩
  rwa [trim_measurableSet_eq hle (MeasurableSet.symmDiff hS' hT')] at ht

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
