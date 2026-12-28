module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Perpendicular

/-! The first axial band has multiplicity at most one. Its energy
is forced by the nonzero lowering, and every linear combination
annihilated by lowering is an excluded primary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

variable (h : Geometry K Δ) (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)))
    (hΔ : Δ < 1) (hs : realSpan K Δ ≤ sector Δ (Magnet.state K Δ 0))
include h hf hΔ

theorem axial_zero (hx : x ∈ axial K Δ i) (he : Eigen (magneticExtension K) Δ d x)
    (hd : d ≤ Δ + 1) (hl : ∀ k : Fin 3, Lowers k x 0) : x = 0 := by
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨a,b,hab,hi',_,_⟩ := perpendicular hk.symm
  refine primary_zero h.conformal h.bounded hf hd (by linarith only [hΔ]) ⟨he,?_⟩
    hab (hx.2 a b hab hi')
  intro k f
  rw [← hl k f,inner_zero_left]

include hs

theorem axial_energy (hx : x ∈ axial K Δ i) (he : Eigen (magneticExtension K) Δ d x)
    (hd : d ≤ Δ + 1) (hn : x ≠ 0) :
    d = Δ + 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ k : Fin 3,
      Lowers k x ((if i = k then c else 0) • Magnet.state K Δ 0) := by
  obtain ⟨c,hc⟩ := axial_lower h hs hx he hd
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hn (axial_zero h hf hΔ hx he hd (by simpa using hc))
  refine ⟨?_,c,hc',hc⟩
  have hl := hc i
  rw [ite_eq_left rfl] at hl
  have ht : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
  have hy := hl.eigen h.conformal h.bounded he _ ht
  rw [map_smul,h.eigen 0 _ ht,smul_comm] at hy
  have hh := smul_left_injective ℝ (smul_ne_zero hc' (h.orthonormal.ne_zero 0)) hy
  rw [Real.rpow_right_inj ht.1 (by norm_num)] at hh
  linarith only [hh]

theorem axial_line (hx : x ∈ axial K Δ i) (he : Eigen (magneticExtension K) Δ (Δ+1) x)
    (hn : x ≠ 0) (hy : y ∈ axial K Δ i) (hm : Eigen (magneticExtension K) Δ d y)
    (hd : d ≤ Δ + 1) : ∃ c : ℝ, y = c • x := by
  by_cases hy' : y = 0
  · exact ⟨0,by rw [hy',zero_smul]⟩
  obtain ⟨_,a,ha,hl⟩ := axial_energy h hf hΔ hs hx he le_rfl hn
  obtain ⟨rfl,b,_,hl'⟩ := axial_energy h hf hΔ hs hy hm hd hy'
  refine ⟨b/a,sub_eq_zero.mp (axial_zero h hf hΔ (i := i)
    (Submodule.sub_mem _ hy (Submodule.smul_mem _ _ hx)) ?_ le_rfl ?_)⟩
  · intro t ht
    rw [map_sub,map_smul,hm t ht,he t ht,smul_sub,smul_comm (b/a)]
  · intro k f
    rw [inner_zero_left,inner_sub_left,real_inner_smul_left,← hl' k f,← hl k f]
    by_cases hk : i = k
    · rw [ite_eq_left hk,ite_eq_left hk,real_inner_smul_left,real_inner_smul_left,
        ← mul_assoc,div_mul_cancel₀ _ ha,sub_self]
    · simp [hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
