module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Projection.Fourth
import Mathlib.Tactic.Positivity

/-! The moment and prediction estimates for the canonical
reading hold with constants common to the family of reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Meet.Reading (Hilbert)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem prediction (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ B : ℕ → ℝ,
    ∃ K : ℝ, 1 ≤ K ∧ ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L n R ℓ : ℕ} {p : Reference.Letters A} {P : Sensor A 0 L} {δ : ℝ} (h : Reported ν p P κ δ),
      δ ≤ δ₀ → 1 ≤ L → Homogeneous p →
      Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
      64 ≤ ℓ → n+3*ℓ ≤ R →
      Fourth ν p P ℓ n R K ∧ Predicted ν p P (Tier.layers h) ℓ n R (C*Real.exp (-(c*ℓ))) := by
  obtain ⟨δ₁,hδ₁,hm⟩ := Tier.gen_moment hν
  obtain ⟨δ₂,hδ₂,hp⟩ := Tier.gen_potential hν
  obtain ⟨δ₃,hδ₃,hc⟩ := climb hν
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),fun κ hκ hκ' B => ?_⟩
  obtain ⟨K,hK,hfour⟩ := hm κ hκ hκ' 4 (by norm_num) B
  obtain ⟨d,hd,D,hD,hgen⟩ := hp κ hκ hκ' B 1 one_pos
  obtain ⟨C,hC,c,hc,hclimb⟩ := (hc κ hκ hκ').2 2 le_rfl
  refine ⟨K,hK,C+D,by positivity,min c d,lt_min hc hd,?_⟩
  intro A _ _ _ _ L n R ℓ p P δ h hδ hL hh hT hℓ hR
  obtain ⟨e₁,e₂,e₃⟩ := show δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ by
    simpa only [le_min_iff] using hδ
  have hℓ' : 1 ≤ ℓ := by omega
  refine ⟨fourth_of_joint hν h hℓ hR (hfour h e₁ hL hT ℓ hℓ'),?_⟩
  obtain ⟨hV,hdec,_⟩ := hgen h e₂ hL hT
  let V := truth h (gen L)
  have hJ : Centered L 7 (fun _ : Site → A => level ν L (gen L)) :=
    supported_centered (supported_level (gen_supported L))
  obtain ⟨hmem,hbound⟩ := hclimb h e₃ hJ hV ℓ hℓ'
  have he := (Meet.Reading.Orbit.Moment.two_le le_rfl hmem).trans hbound
  have hs := Contact.prefix_error h.entries_pos (V := V) hd hdec (3*ℓ)
  intro i hi
  refine (mean_error hν h hh hi (by omega : ℓ+1+7+n ≤ R)
    (rung_centered h ℓ).toLocal (window_box hi hR) V).trans ((add_le_add he hs).trans ?_)
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hD.le)
  · exact mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)
  exact mul_le_mul (min_le_right ..) (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
