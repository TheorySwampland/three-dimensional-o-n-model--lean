module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Projection

/-! Prepare all endpoints by the same magnetic insertion. Their
transverse cancellation and both signed vacuum responses now
follow from the projected trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

open NonGaussian (betaChi)
open Neutral.Dipole (base)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {e d : ℝ} {L : Bond.Line Q}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)
    (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) (hw : WordBound Q)
    (hd : L.Dimension e) (hu : L.Dominates μ)

open Neutral (ground)
open Neutral.Angular (exponent)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def leg (J : E →ₗᵢ[ℝ] Magnetic K Δ) (d : ℝ) (i : Fin 3) : Option E → Magnetic K Δ
  | none => pole K Δ (site i)
  | some x => prepare K Δ d i (J x)

variable (J : E →ₗᵢ[ℝ] Magnetic r.K Δ) (hc : ∀ x, J x ∈ neutral r.K Δ)
    (he : ∀ x, Eigen (magneticExtension r.K) Δ d (J x)) (h₀ : 0 < d) (hl : d ≤ e)
    {i j : Fin 3} {t : ℝ}
include h hw hc

theorem leg_real (i : Fin 3) (v : Option E) : leg J d i v ∈ realSpan r.K Δ := by
  cases v with
  | none => exact pole_real (site_ne i) (site_inside i)
  | some x => exact real r h hw i d (hc x)

include hν hS hp hQ hd hu he h₀ hl

theorem leg_balanced (hij : i ≠ j) (v : Option E) : Balanced j (leg J d i v) := by
  cases v with
  | none => exact balanced_site h hij
  | some x =>
    filter_upwards [eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))] with t ht
    have ha : UnitRadius t := ⟨ht.1,ht.2.le.trans (by norm_num)⟩
    have hb : radius (t • location j) < 1/4 := by
      rw [radius_smul ht.1.le]
      exact (mul_le_of_le_one_right ht.1.le (pole_inside j).le).trans_lt ht.2
    have hn := smul_ne_zero ht.1.ne' (pole_ne j)
    have hf {y : Point 2} := answer hν hS hp hQ r h hw hd hu i (hc x) (he x) h₀ hl (y := y)
    have hm : radius (t • -location j) < 1/4 := by rwa [smul_neg,radius_neg]
    apply mul_left_cancel₀ (inv_ne_zero (Real.rpow_pos_of_pos ht.1 Δ).ne')
    rw [← real_inner_smul_right,← real_inner_smul_right]
    change ⟪prepare r.K Δ d i (J x),normalized (magneticExtension r.K) Δ Δ t (pole r.K Δ (location j))⟫_ℝ =
      ⟪prepare r.K Δ d i (J x),normalized (magneticExtension r.K) Δ Δ t (pole r.K Δ (-location j))⟫_ℝ
    rw [h.flow_pole (pole_ne j) (pole_inside j) ha,h.flow_pole (neg_ne_zero.mpr (pole_ne j))
      (by rw [radius_neg]; exact pole_inside j) ha,hf hn hb,
      hf (smul_ne_zero ht.1.ne' (neg_ne_zero.mpr (pole_ne j))) hm,transverse hij]

theorem leg_response [FiniteDimensional ℝ E] (i : Fin 3) (v : Option E) (b : Bool)
    (ht : 0 < t) (ht' : t < 1/4) :
    ⟪leg J d i v,normalized (magneticExtension r.K) Δ Δ t
      (pole r.K Δ (signed b (site i)))⟫_ℝ =
    Neutral.Angular.response (ground (Neutral.Dipole.source J) v) (exponent Δ d v)
      (signed b (shrink*t)) := by
  have ha : UnitRadius t := ⟨ht,ht'.le.trans (by norm_num)⟩
  cases v with
  | none =>
    have hh := h.pair_read (site_ne i) (site_inside i) ha b
    rw [site_radius,show (1/2:ℝ)^2 = shrink by norm_num [shrink]] at hh
    rw [leg,ground,exponent,Neutral.Angular.response,one_mul]
    exact hh
  | some x =>
    have hy : signed b (site i) ≠ 0 := by cases b <;> simp [signed,site_ne]
    have hy' : radius (signed b (site i)) < 1 := by cases b <;> simp [signed,radius_neg,site_inside]
    have hh : radius (t • signed b (site i)) < 1/4 := by
      rw [radius_smul ht.le]
      exact (mul_le_of_le_one_right ht.le hy'.le).trans_lt ht'
    rw [leg,h.flow_pole hy hy' ha,answer hν hS hp hQ r h hw hd hu i (hc x) (he x)
      h₀ hl (smul_ne_zero ht.ne' hy) hh,polar i b ha,ground,Neutral.Dipole.source_test]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
