module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Table

/-! At a vanishing dose, every moving compact magnetic word has
the same limit as at the critical point. Only a fixed support
radius is used for the table in this comparison. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Insertion (Base)
open Equator.Rigid (factor)
open Dipole (corr)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u n : ℕ → ℕ} {hu : ∀ i, 0 < u i} {s : ℕ → ℝ} {k M : ℕ}

open PowerSeries
open Insertion (Approach dressed controlled_moving pinnedSeries_none)
open Exterior (Controlled total compact insertion continuous_insertion gridWord)

variable {X : Config 2 (k+k)} {x : ℕ → Config 2 (k+k)}

/-- The heated row at n, written at the smaller mesh u. -/
theorem small_temp (b : Base ν S hS p) (hu : ∀ i, 0 < u i) (hn : ∀ i, 0 < n i)
    (h : Tendsto (fun i => (u i:ℝ) / n i) atTop (𝓝 0)) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝[≥] 0) ∧ ∀ᶠ i in atTop,
      temperature betaChi (Unit.T ν) (u i) (s i) = temperature betaChi (Unit.T ν) (n i) 1 := by
  let s (i : ℕ) := 1 * (Unit.T ν (u i) / Unit.T ν (n i))
  have he (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop, s i ∈ Set.Icc 0 δ ∧
      temperature betaChi (Unit.T ν) (u i) (s i) = temperature betaChi (Unit.T ν) (n i) 1 := by
    obtain ⟨κ,hκ,_,hk⟩ := Insertion.small_dose b.free b.nonzero b.recovers zero_le_one hδ
    filter_upwards [h.eventually_le_const hκ] with i hi
    exact hk _ _ (hu i) ((div_le_iff₀ (Nat.cast_pos.mpr (hn i))).mp hi) 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨s,tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,?_⟩,
    (he 1 zero_lt_one).mono fun _ hi => hi.2⟩
  · intro ε hε
    filter_upwards [he _ (half_pos hε)] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hi.1.1]
    exact hi.1.2.trans_lt (half_lt_self hε)
  exact (he 1 zero_lt_one).mono fun _ hi => hi.1.1

theorem vacuum_value {a : ℕ → ℝ}
    (h : Controlled (fun i => dressed ν (Unit.T ν) (M+1) (u i) 12 1) a) :
    total a 0 = 1 := by
  have ha : a 0 = 1 := by
    refine tendsto_nhds_unique (h.2 0) (tendsto_const_nhds.congr fun i => ?_)
    rw [coeff_zero_eq_constantCoeff_apply,Insertion.dressed_constant]
  simp [total,ha,zero_pow_eq]

theorem table_movement (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hi : Function.Injective X) (hb : ∀ j, ‖X j‖ < 1) (hx : Tendsto x atTop (𝓝 X))
    (hs : Tendsto s atTop (𝓝 0)) (M : ℕ) :
    Tendsto (fun i => compact ν S p (Unit.T ν) (s i) M (u i) (hu i) (x i) -
      factor ν S p (u i) (hu i) ^ k *
        corr ν (gridWord (Collision.cell (reciprocal (u i) (hu i)) ∘ x i))) atTop (𝓝 0) := by
  let Z₀ : Config 2 0 := fun i => Fin.elim0 i
  let e₀ : Fin 0 → Fin 3 := fun i => Fin.elim0 i
  let z₀ : ℕ → Fin 0 → LatticeBond := fun _ i => Fin.elim0 i
  have ha : Approach u hu Z₀ e₀ X z₀ x :=
    ⟨⟨fun _ l => Fin.elim0 l,tendsto_pi_nhds.mpr fun l => Fin.elim0 l⟩,hx⟩
  obtain ⟨a,ha',_⟩ := (b.meshes hm hm).controlled M
    (Fin.append_injective_iff.mpr ⟨fun {i} => Fin.elim0 (i : Fin 0),hi,
      fun i => Fin.elim0 (i : Fin 0)⟩)
    (fun i => by
      induction i using Fin.addCases with
      | left i => exact Fin.elim0 i
      | right i => rw [Fin.append_right]; exact hb i) ha ha
  let F (i : ℕ) := insertion ν S p (u i) (hu i) (x i)
  have hn : Controlled (fun i => dressed ν (Unit.T ν) (M+1) (u i) 12 (F i)) a := by
    have he (i) := pinnedSeries_none (ν := ν) (T := Unit.T ν) (M := M+1) (K := 12)
      (hu i) (z₀ i) (continuous_insertion ν S p (u i) (hu i) (x i))
    simp only [he] at ha'
    exact ha'
  obtain ⟨d,hd,_⟩ := (b.meshes hm hm).vacuum M
  obtain ⟨sn,hn'⟩ := controlled_moving hn hs
  obtain ⟨sd,hd'⟩ := controlled_moving hd hs
  rw [vacuum_value hd] at hd'
  have he : total a 0 = a 0 := by simp [total,zero_pow_eq]
  rw [he] at hn'
  have ht := (hn'.div hd' one_ne_zero).sub (hn.2 0)
  rw [div_one,sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [sn,sd,hd'.eventually_ne one_ne_zero] with i hi₁ hi₂ hi₃
  have hF := continuous_insertion ν S p (u i) (hu i) (x i)
  rw [Pi.div_apply,dressed,dressed,← Dose.quotient
    (Dose.continuous_score ν (Unit.T ν) (M+1) (u i)) hF hi₁ hi₂ hi₃,
    coeff_zero_eq_constantCoeff_apply,map_mul,
    Dose.Forest.constant_series _ _ (Dose.Cumulant.vacuum_empty _ _ _ _ _),
    Dose.source_zero,one_mul]
  simp only [F,insertion,integral_const_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
