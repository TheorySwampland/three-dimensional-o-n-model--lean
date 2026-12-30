module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Beyond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separated exterior motion suffices for the intermediate wall estimate.
The physical radius may be chosen after the cluster law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (Measured axialUnit axialUnit_limit Growth)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {L M : ℝ}

theorem beyond_of_travels (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ρ : ℝ in atTop, ∀ {p : RealTest} {Q : FieldLaw 2} {R : Spacing},
      p ≠ 0 → Measured ν S p → Q ∈ clusterLaws ν S p →
      Travels hν S p Q R L M ρ → Signal.Beyond hν S p Q R ρ C := by
  obtain ⟨C,hC,hlim⟩ := limit_moves (z := axialUnit hν) hν hS hL hM
  refine ⟨C,hC.le,?_⟩
  filter_upwards [hlim,eventually_gt_atTop (16:ℝ)] with ρ hh hρ
  intro p Q R hp hw hQ hT r hr hl X P hP hx
  have ha : Vanishing (sampleMesh R ∘ r) := (vanishing R).comp hr
  have hrad := (radius_limit R).comp hr
  have hgap := mul_lt_mul_of_pos_right hρ R.property
  have hB := mul_nonneg hC.le hP
  suffices h : Away hν S (sampleMesh R ∘ r) (fun i => (X i).val) Q (ρ*R.val) (C*P) from
    fun {_} _ A hA hout ε hε => Off.full hν hS hp hw ha hl hr hrad hgap X hP hx hB
      (away hν hS hp hw ha hl hr hrad hgap X hP hx hB h) A hA hout ε hε
  intro ι _ A hA hsep hout ε hε
  refine Cap.eventually_of_frequently fun φ hφ => ?_
  have hφ' := hφ.tendsto_atTop
  have hr' := hr.comp hφ'
  have hl' := hl.comp hφ'
  have hx' := hφ'.eventually hx
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hlim' := axialUnit_limit hν hS hp ((vanishing R).comp hr') hl' (hg.unit hν hS hp hQ)
  have hs := (Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ).normalized
  exact hh hlim' hs R.property hr' ((radius_limit R).comp hr') hP hx' hA hout
    (hT (r ∘ φ) hr' hl' (fun i => X (φ i)) P hP hx' A hA hsep hout) ε hε

theorem middle_of_travels (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hT : ∀ᶠ ρ : ℝ in atTop, ∀ R : Spacing, Travels hν S p Q R L M ρ) :
    ∃ R : Spacing, R.val < 1/4096 ∧ ∃ C ≥ (0:ℝ), Middle ν S p Q R C := by
  obtain ⟨C,hC,hb⟩ := beyond_of_travels hν hS hL hM
  obtain ⟨ρ,hρ,ht⟩ := (hb.and hT).exists
  obtain ⟨D,hD⟩ := exists_nat_gt (max 1 (ρ/256))
  have hD₁ : (1:ℝ) < D := (le_max_left ..).trans_lt hD
  have hD₂ : ρ < 256*(D:ℝ) := by
    have := (le_max_right ..).trans_lt hD
    rwa [div_lt_iff₀ (by norm_num),mul_comm] at this
  have hpos : 0 < (D:ℝ) := zero_lt_one.trans hD₁
  let R : Spacing := ⟨1/(100000*(D:ℝ)),div_pos one_pos (mul_pos (by norm_num) hpos)⟩
  have he : (D:ℝ)*R.val = 1/100000 := by
    change (D:ℝ)*(1/(100000*(D:ℝ))) = _
    field_simp
  have hR : R.val < 1/4096 := by
    have : R.val ≤ (D:ℝ)*R.val := le_mul_of_one_le_left R.property.le hD₁.le
    linarith only [this,he]
  have hm := Signal.middle hν hS hp (D := D) (by exact_mod_cast hD₁.le) hD₂
    (by rw [mul_assoc (64:ℝ),he]; norm_num) hC (hρ hp hw hQ (ht R))
  exact ⟨R,hR,2*C,by positivity,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
