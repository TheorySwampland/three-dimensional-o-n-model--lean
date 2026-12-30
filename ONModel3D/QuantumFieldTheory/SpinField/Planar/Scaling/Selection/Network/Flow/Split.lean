module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The gap integral of the two sides of a sphere is almost additive. A
larger upper end costs the logarithm of the ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Volume MeasureTheory Set Metric
open QFTInfra.Foundation (Point radius)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {z : ι → Point 2} {s : ι → ℝ}
    {z' : κ → Point 2} {s' : κ → ℝ}

omit [Fintype ι] in
theorem mass_nonneg (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) : 0 ≤ mass z s u := measureReal_nonneg

omit [Fintype ι] in
/-- Above the diameter all balls lie in one ball of twice the radius. -/
theorem mass_large (z : ι → Point 2) (s : ι → ℝ) {D u : ℝ} (hD : ∀ i j, radius (z i - z j) ≤ D)
    (hu : 0 < u) (h : D ≤ u) : mass z s u ≤ 8*unitVolume*u^3 := by
  have hv := unitVolume_pos
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · have : balls z s u = ∅ := by
      unfold balls
      exact iUnion_of_empty _
    rw [mass,this,measureReal_empty]
    positivity
  have hs : balls z s u ⊆ ball (center (z j)) (2*u) := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_iUnion.mp hx
    have h₁ := dist_triangle x (center (z i)) (center (z j))
    rw [dist_center] at h₁
    have h₂ := hD i j
    have h₃ : dist x (center (z i)) < u := hx
    change dist x (center (z j)) < 2*u
    linarith only [h₁,h₂,h₃,h]
  refine (measureReal_mono hs measure_ball_lt_top.ne).trans_eq ?_
  rw [ball_volume _ (by positivity)]
  ring

omit [Fintype ι] in
theorem density_large (z : ι → Point 2) (s : ι → ℝ) {D u : ℝ}
    (hD : ∀ i j, radius (z i - z j) ≤ D) (hu : 0 < u) (h : D ≤ u) :
    density z s u ≤ 8*unitVolume*u⁻¹ := by
  refine (div_le_div_of_nonneg_right (mass_large z s hD hu h) (by positivity)).trans_eq ?_
  field_simp

/-- Integrating beyond the diameter costs the logarithm of the ratio. -/
theorem omega_beyond (hz : ∀ i, 0 < s i) {D D' : ℝ} (hD : ∀ i j, radius (z i - z j) ≤ D)
    (hD₀ : 0 < D) (h : D ≤ D') :
    omega z s D' ≤ omega z s D + 8*unitVolume*Real.log (D'/D) := by
  have hi := Volume.integrable z s D' hz
  have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Icc D D') :=
    continuousOn_id.inv₀ fun u hu => (hD₀.trans_le hu.1).ne'
  have hi' := (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  unfold omega
  rw [← Ioc_union_Ioc_eq_Ioc hD₀.le h,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right h)) (hi.mono_set (Ioc_subset_Ioc_left hD₀.le))]
  refine add_le_add le_rfl ?_
  have h₁ : ∫ u in Ioc D D', u⁻¹ = Real.log (D'/D) := by
    rw [← intervalIntegral.integral_of_le h,integral_inv_of_pos hD₀ (hD₀.trans_le h)]
  rw [← h₁,← integral_const_mul]
  exact setIntegral_mono_on (hi.mono_set (Ioc_subset_Ioc_left hD₀.le)) (hi'.const_mul _)
    measurableSet_Ioc fun u hu => density_large z s hD (hD₀.trans hu.1) hu.1.le

theorem omega_mono (hz : ∀ i, 0 < s i) {D D' : ℝ} (h : D ≤ D') : omega z s D ≤ omega z s D' :=
  setIntegral_mono_set (Volume.integrable z s D' hz) (Filter.Eventually.of_forall
    fun u => density_nonneg z s u) (Filter.Eventually.of_forall (Ioc_subset_Ioc_right h))

/-- Fewer labels have a smaller gap integral. -/
theorem omega_comp (hz : ∀ i, 0 < s i) (f : κ → ι) (D : ℝ) :
    omega (z ∘ f) (s ∘ f) D ≤ omega z s D := by
  refine setIntegral_mono_on (Volume.integrable _ _ D fun k => hz (f k))
    (Volume.integrable z s D hz) measurableSet_Ioc fun u hu => ?_
  refine div_le_div_of_nonneg_right (measureReal_mono ?_ (mass_finite z s u).ne) (by positivity)
  intro x hx
  obtain ⟨k,hk,hx⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨f k,hk,hx⟩

/-- The labels inside a sphere and the labels outside do not share scales
below its radius. -/
theorem omega_split (hz : ∀ i, 0 < s i) (hz' : ∀ k, 0 < s' k) {c : Point 2} {R D D₁ : ℝ}
    (hR : 0 < R) (hin : ∀ i, radius (z i - c) ≤ R/4)
    (hout : ∀ k, s' k ≤ R → 4*R ≤ radius (z' k - c)) (hD : R ≤ D) (hD₁ : R ≤ D₁) :
    omega z s D₁ + omega z' s' D ≤ omega (Sum.elim z z') (Sum.elim s s') D +
      8*unitVolume*Real.log (D₁/R) := by
  have hpos : ∀ j, 0 < Sum.elim s s' j := Sum.rec hz hz'
  have hdist (i j : ι) : radius (z i - z j) ≤ R := by
    have h₁ := dist_triangle_right (center (z i)) (center (z j)) (center c)
    simp only [dist_center] at h₁
    linarith only [h₁,hin i,hin j,hR]
  have hbelow (u : ℝ) (hu : u ∈ Ioc 0 R) : density z s u + density z' s' u ≤
      density (Sum.elim z z') (Sum.elim s s') u := by
    rw [density,density,density,← add_div]
    refine div_le_div_of_nonneg_right ?_ (by have := hu.1; positivity)
    have hd : Disjoint (balls z s u) (balls z' s' u) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨i,_,hx⟩ := mem_iUnion.mp hx
      obtain ⟨k,hk,hy⟩ := mem_iUnion.mp hy
      have h₁ : dist x (center (z i)) < u := hx
      have h₂ : dist x (center (z' k)) < u := hy
      have h₃ := hout k (hk.trans hu.2)
      have h₄ := hin i
      rw [← dist_center] at h₃ h₄
      have h₅ := dist_triangle_left (center (z' k)) (center c) x
      have h₆ := dist_triangle x (center (z i)) (center c)
      have h₇ := hu.2
      linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hR]
    rw [mass,mass,mass,← measureReal_union hd (measurableSet_balls z' s' u)
      (mass_finite z s u).ne (mass_finite z' s' u).ne]
    refine measureReal_mono ?_ (mass_finite _ _ u).ne
    rintro x (hx | hx)
    · obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨.inl i,hi,hx⟩
    · obtain ⟨k,hk,hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨.inr k,hk,hx⟩
  have hcut (h : ℝ → ℝ) (hh : IntegrableOn h (Ioc 0 D)) :
      ∫ u in Ioc 0 D, h u = (∫ u in Ioc 0 R, h u) + ∫ u in Ioc R D, h u := by
    rw [← Ioc_union_Ioc_eq_Ioc hR.le hD,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hh.mono_set (Ioc_subset_Ioc_right hD))
      (hh.mono_set (Ioc_subset_Ioc_left hR.le))]
  have h₁ := omega_beyond (z := z) hz hdist hR hD₁
  have hi' := Volume.integrable z' s' D hz'
  have hi'' := Volume.integrable (Sum.elim z z') (Sum.elim s s') D hpos
  have h₂ := hcut _ hi'
  have h₃ := hcut _ hi''
  have h₄ : omega z s R + ∫ u in Ioc 0 R, density z' s' u ≤
      ∫ u in Ioc 0 R, density (Sum.elim z z') (Sum.elim s s') u := by
    unfold omega
    have hi := Volume.integrable z s R hz
    have hj := hi'.mono_set (Ioc_subset_Ioc_right hD)
    rw [← integral_add hi hj]
    exact setIntegral_mono_on (hi.add hj) (hi''.mono_set (Ioc_subset_Ioc_right hD))
      measurableSet_Ioc hbelow
  have h₅ : ∫ u in Ioc R D, density z' s' u ≤
      ∫ u in Ioc R D, density (Sum.elim z z') (Sum.elim s s') u := by
    refine setIntegral_mono_on (hi'.mono_set (Ioc_subset_Ioc_left hR.le))
      (hi''.mono_set (Ioc_subset_Ioc_left hR.le)) measurableSet_Ioc fun u hu => ?_
    have hu₀ := hR.trans hu.1
    refine div_le_div_of_nonneg_right (measureReal_mono ?_ (mass_finite _ _ u).ne) (by positivity)
    intro x hx
    obtain ⟨k,hk,hx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨.inr k,hk,hx⟩
  change omega z' s' D = _ at h₂
  change omega (Sum.elim z z') (Sum.elim s s') D = _ at h₃
  linarith only [h₁,h₂,h₃,h₄,h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
