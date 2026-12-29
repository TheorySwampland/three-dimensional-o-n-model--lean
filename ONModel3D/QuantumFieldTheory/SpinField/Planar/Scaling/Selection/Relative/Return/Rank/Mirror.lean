module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result

import Mathlib.Probability.CondVar

/-! The variance contributed by the full zero plane is bounded by
the conditional covariance of a reading with its reflected copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror

open Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Recovery.Cell (information information_eq)
open Recovery.Plane (face face_le)
open Stiffness.Markov (level reindex mirror mirror_level mirror_preserving given_mul given_mirror mirror_measurable)

local notation "Ω" => SpinConfiguration 2
local notation "ambient" => (MeasurableSpace.pi : MeasurableSpace Ω)

abbrev lower := information {x : Site | x 0 < 0}

abbrev finiteFace (n : ℕ) := information (level 0 0 ∩ (box n : Set Site))

abbrev report (p : Site) (h n : ℕ) := information (record p h (box n) : Set Site)

def reflect (F : Ω → ℝ) : Ω → ℝ := fun ω => F (reindex (mirror 0 0) ω)

abbrev covariance (μ : Measure Ω) (Z : MeasurableSpace Ω) (F : Ω → ℝ) (ω : Ω) :=
  μ[F * reflect F | Z] ω - μ[F | Z] ω * μ[reflect F | Z] ω

private theorem observed_mono {U V : Set Site} (h : U ⊆ V) : information U ≤ information V := by
  rw [information_eq,information_eq]
  exact CenterPlane.observed_mono h

private theorem record_subset (p : Site) (h n : ℕ) :
    (record p h (box n) : Set Site) ⊆ level 0 0 ∩ (box n : Set Site) := by
  intro x hx
  have hx' := Finset.mem_filter.mp hx
  exact ⟨hx'.2.1,hx'.1⟩

theorem report_le_finite (p : Site) (h n : ℕ) : report p h n ≤ finiteFace n :=
  observed_mono (record_subset p h n)

theorem finite_le_face (n : ℕ) : finiteFace n ≤ face := by
  change information (level 0 0 ∩ (box n : Set Site)) ≤ CenterPlane.observed 2 (level 0 0)
  rw [← information_eq (level 0 0)]
  exact observed_mono Set.inter_subset_left

theorem lower_le : lower ≤ inferInstanceAs (MeasurableSpace Ω) := Recovery.Cell.information_le _

variable {ν : ProbabilityMeasure Ω} {T : Set Site} {F : Ω → ℝ}

private theorem reflect_given (hν : IsFreeBoundaryState betaChi ν) (hT : T ⊆ level 0 0)
    (hF : Integrable F ν.toMeasure) :
    ν.toMeasure[reflect F | information T] =ᵐ[ν.toMeasure] ν.toMeasure[F | information T] := by
  have hT' (x : Site) : mirror 0 0 x ∈ T ↔ x ∈ T := by
    constructor
    · intro hx
      have hl := mirror_level (hT hx)
      have hp : mirror 0 0 x = x := (mirror 0 0).injective hl
      exact hp ▸ hx
    · intro hx
      rwa [mirror_level (hT hx)]
  rw [information_eq]
  refine (Stiffness.Markov.condExp_reindex (mirror 0 0)
    (mirror_preserving betaChi_pos (Recovery.Plane.phase hν) 0 0) hT' hF).trans ?_
  refine .of_forall fun ω => ?_
  exact (CenterPlane.dependsOn_of_observed (stronglyMeasurable_condExp
    (m := CenterPlane.observed 2 T) (μ := ν.toMeasure) (f := F)).measurable)
      (fun x hx => congrArg ω (mirror_level (hT hx)))

theorem full_of_subset (hν : IsFreeBoundaryState betaChi ν) (hT : T ⊆ level 0 0)
    (hF : Measurable[lower ⊔ information T] F) (hb : ∀ ω, |F ω| ≤ 1) :
    (∫ ω, (ν.toMeasure[F | face] ω - ν.toMeasure[F | information T] ω)^2 ∂ν.toMeasure) =
      ∫ ω, covariance ν.toMeasure (information T) F ω ∂ν.toMeasure := by
  let μ : Measure[ambient] Ω := ν.toMeasure
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ν.toMeasure)
  let Z := information T
  let P := μ[F | face]
  let Q := μ[F | Z]
  have hZ : Z ≤ face := by
    change information T ≤ CenterPlane.observed 2 (level 0 0)
    rw [← information_eq (level 0 0)]
    exact observed_mono hT
  have hZ' : Z ≤ ambient := hZ.trans face_le
  have hF₀ : MemLp F 2 μ :=
    MemLp.of_bound (hF.mono (sup_le lower_le hZ') le_rfl).aestronglyMeasurable 1
      (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
  have hFM : StronglyMeasurable[CenterPlane.observed 2 (Stiffness.Markov.lower 0 0)] F := by
    refine (hF.mono (sup_le ?_ ?_) le_rfl).stronglyMeasurable
    · change information {x : Site | x 0 < 0} ≤ _
      rw [information_eq]
      exact CenterPlane.observed_mono (fun x hx => show x 0 ≤ 0 from le_of_lt (show x 0 < 0 from hx))
    · exact hZ.trans (CenterPlane.observed_mono (fun _ hx => le_of_eq hx))
  have hG : MemLp (reflect F) 2 μ := hF₀.comp_measurePreserving (mirror_preserving betaChi_pos (Recovery.Plane.phase hν) 0 0)
  have hpair : μ[F * reflect F | face] =ᵐ[μ] P^2 := by
    refine (given_mul betaChi_pos (Recovery.Plane.phase hν) (hF₀.integrable one_le_two) hFM
      (hG.integrable one_le_two) (mirror_measurable hFM) (hF₀.integrable_mul hG)).trans ?_
    filter_upwards [given_mirror betaChi_pos (Recovery.Plane.phase hν) (i := 0) (c := 0) (hF₀.integrable one_le_two)]
      with ω hω
    change P ω * (μ[reflect F | face]) ω = (P ω)^2
    change μ[reflect F | face] ω = P ω at hω
    rw [hω,sq]
  have hprod : μ[F * reflect F | Z] =ᵐ[μ] μ[P^2 | Z] :=
    (condExp_condExp_of_le hZ face_le).symm.trans (condExp_congr_ae hpair)
  have hmean : μ[P | Z] =ᵐ[μ] Q := condExp_condExp_of_le hZ face_le
  have hP : MemLp P 2 μ := hF₀.condExp one_le_two
  have hvar : Var[P; μ | Z] =ᵐ[μ] covariance μ Z F := by
    refine (condVar_ae_eq_condExp_sq_sub_sq_condExp hZ' hP).trans ?_
    filter_upwards [hprod,hmean,reflect_given hν hT (hF₀.integrable one_le_two)] with ω hp hq hg
    change μ[P^2 | Z] ω - (μ[P | Z] ω)^2 =
      μ[F * reflect F | Z] ω - Q ω * μ[reflect F | Z] ω
    rw [← hp,hq,hg,sq]
  calc
    _ = ∫ ω, (P ω - (μ[P | Z]) ω)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hmean] with ω hw
      rw [hw]
    _ = ∫ ω, (Var[P; μ | Z]) ω ∂μ := (integral_condExp (f := (P - μ[P | Z])^2) hZ').symm
    _ = _ := integral_congr_ae hvar

theorem full (hν : IsFreeBoundaryState betaChi ν) {p : Site} {h n : ℕ}
    (hF : Measurable[lower ⊔ report p h n] F) (hb : ∀ ω, |F ω| ≤ 1) :
    (∫ ω, (ν.toMeasure[F | face] ω - ν.toMeasure[F | report p h n] ω)^2 ∂ν.toMeasure) =
      ∫ ω, covariance ν.toMeasure (report p h n) F ω ∂ν.toMeasure :=
  full_of_subset hν ((record_subset p h n).trans Set.inter_subset_left) hF hb

theorem finite (hν : IsFreeBoundaryState betaChi ν) {p : Site} {h n : ℕ}
    {J : MeasurableSpace Ω} (hJ : J ≤ lower)
    (hF : Measurable[J ⊔ report p h n] F) (hb : ∀ ω, |F ω| ≤ 1) :
    let _ : MeasurableSpace Ω := ambient
    (∫ ω, (ν.toMeasure[F | finiteFace n] ω - ν.toMeasure[F | report p h n] ω)^2 ∂ν.toMeasure) ≤
      ∫ ω, covariance ν.toMeasure (report p h n) F ω ∂ν.toMeasure := by
  let : MeasurableSpace Ω := ambient
  let μ : Measure[ambient] Ω := ν.toMeasure
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ν.toMeasure)
  let Z := report p h n
  let X := finiteFace n
  let P := μ[F | face]
  let Q := μ[F | Z]
  have hZ : Z ≤ X := report_le_finite p h n
  have hX := (finite_le_face n).trans face_le
  have hF₀ : MemLp F 2 μ :=
    MemLp.of_bound (hF.mono (sup_le (hJ.trans lower_le) (hZ.trans hX)) le_rfl).aestronglyMeasurable 1
      (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
  have hp : μ[P | X] =ᵐ[μ] μ[F | X] := condExp_condExp_of_le (finite_le_face n) face_le
  have hq : μ[Q | X] = Q := condExp_of_stronglyMeasurable hX
    (stronglyMeasurable_condExp.mono hZ) integrable_condExp
  have hPLp : MemLp P 2 μ := hF₀.condExp one_le_two
  have hQLp : MemLp Q 2 μ := hF₀.condExp one_le_two
  have hcon := Recovery.Strong.Extension.contraction (mΩ := ambient) (μ := μ) (X := P) (Y := Q) X hPLp hQLp
  refine (Eq.trans_le (integral_congr_ae ?_) hcon).trans ?_
  · filter_upwards [hp] with ω hw
    change _ = ((μ[P | X]) ω - (μ[Q | X]) ω)^2
    rw [hw,hq]
  · exact (full hν (hF.mono (sup_le_sup hJ le_rfl) le_rfl) hb).le

theorem full_abs (hν : IsFreeBoundaryState betaChi ν) {p : Site} {h n : ℕ}
    (hF : Measurable[lower ⊔ report p h n] F) (hb : ∀ ω, |F ω| ≤ 1) :
    (∫ ω, (ν.toMeasure[F | face] ω - ν.toMeasure[F | report p h n] ω)^2 ∂ν.toMeasure) ≤
      ∫ ω, |covariance ν.toMeasure (report p h n) F ω| ∂ν.toMeasure := by
  rw [full hν hF hb]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (covariance ν.toMeasure (report p h n) F)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror
end
