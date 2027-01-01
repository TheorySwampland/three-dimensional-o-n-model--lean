module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Positive

/-! Linearity in the compact direction and order on raw Laplace transforms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {X : Observable}


theorem Local.sub (ha : Local a) (hb : Local b) : Local (a-b) := by
  obtain ⟨Λ,h⟩ := ha
  obtain ⟨Ω,g⟩ := hb
  exact ⟨Λ ∪ Ω,fun i hi => by
    simp only [Finset.mem_union,not_or] at hi
    rw [Pi.sub_apply,h i hi.1,g i hi.2,sub_zero]⟩

theorem Local.smul (ha : Local a) (r : ℝ) : Local (r • a) := by
  obtain ⟨Λ,h⟩ := ha
  exact ⟨Λ,fun i hi => by rw [Pi.smul_apply,h i hi,smul_zero]⟩

theorem field_sub (ha : Local a) (hb : Local b) (σ : SpinConfiguration 2) :
    field (a-b) σ = field a σ - field b σ := by
  obtain ⟨Λ,hm,hn,hp⟩ := (ha.eventually.and (hb.eventually.and (ha.sub hb).eventually)).exists
  rw [field_eq hm,field_eq hn,field_eq hp,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => sub_mul ..

theorem field_smul (a : Site → ℝ) (r : ℝ) (σ : SpinConfiguration 2) :
    field (r • a) σ = r * field a σ := by
  simp only [field,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

theorem pairing_field_sub (h : Continuous X) (ha : Local a) (hb : Local b) :
    pairing ν X (field (a-b)) = pairing ν X (field a) - pairing ν X (field b) := by
  simp only [pairing,field_sub ha hb,mul_sub]
  exact integral_sub ((IsBoundedObservable.of_continuous (h.mul ha.continuous)).integrable ν)
    ((IsBoundedObservable.of_continuous (h.mul hb.continuous)).integrable ν)

theorem pairing_field_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (a : Site → ℝ) (r : ℝ) : pairing ν X (field (r • a)) = r * pairing ν X (field a) := by
  simp only [pairing,field_smul,mul_left_comm (X _) r,integral_const_mul]

theorem Positive.mono_field (h : Positive ν X) (ha : Local a) (hb : Local b) (he : a ≤ b) :
    pairing ν X (field a) ≤ pairing ν X (field b) := by
  apply sub_nonneg.mp
  rw [← pairing_field_sub h.1 hb ha]
  exact (h.field_mul (hb.sub ha) (sub_nonneg.mpr he)).total

theorem Positive.mono_tilt (h : Positive ν X) (ha : Local a) (hb : Local b)
    (h₀ : 0 ≤ a) (he : a ≤ b) :
    pairing ν X (tilt a) ≤ pairing ν X (tilt b) := by
  let Y : Observable := fun σ => X σ * tilt a σ
  have hy : Positive ν Y := h.tilt_mul ha h₀
  have hs := Pressure.real_expansion ν (IsBoundedObservable.of_continuous hy.1) (hb.sub ha).continuous
  have hi := hs.summable.le_tsum 0 (fun n _ => hy.coeff (hb.sub ha) (sub_nonneg.mpr he) n)
  rw [hs.tsum_eq] at hi
  have hp (σ : SpinConfiguration 2) : Y σ * exp (field (b-a) σ) = X σ * tilt b σ := by
    rw [field_sub hb ha,show Y σ = X σ * exp (field a σ) from rfl,mul_assoc,← exp_add,
      add_sub_cancel]
    rfl
  simpa only [Pressure.term,pairing,hp,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one]
    using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
