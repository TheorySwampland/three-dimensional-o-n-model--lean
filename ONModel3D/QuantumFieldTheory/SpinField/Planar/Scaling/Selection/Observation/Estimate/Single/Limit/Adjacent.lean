module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Fit

/-! Compare two approximants on the same wall. The lower prediction
for the central spin turns this into a coefficient estimate, with a
uniform constant for successive outer radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin)

variable {ν : State} {α C H W b c : ℝ} {l R S : ℕ} {X : Fin 2 → Observable}

theorem spin_support {F : Observable} (hs : DependsOn F (box l : Set Site))
    (hr : l ≤ R) (b : ℝ) (i : Fin 2) :
    DependsOn (F - b • spin i) (box R : Set Site) :=
  fun _ _ h => congrArg₂ (· - ·)
    (hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hr)) h)
    (congrArg (b • ·) ((spin_local R).support i h))

theorem separation (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hr : 1 ≤ R) {F : Observable} (hf : IsBoundedObservable F) (b c : ℝ) :
    |b-c| * leg ν R ≤ 40*C*H * (prediction (F - c • spin 0) R +
      prediction (F - b • spin 0) R) := by
  have hs : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  have hu := hf.sub (hs.smul c)
  have hv := hf.sub (hs.smul b)
  have hC := a.constant_pos
  refine (mul_le_mul_of_nonneg_left (spin_lower a hH hp hr 0) (abs_nonneg _)).trans ?_
  rw [mul_left_comm,← prediction_smul, sub_smul,
    show b • spin 0 - c • spin 0 = (F - c • spin 0) - (F - b • spin 0) by abel]
  exact mul_le_mul_of_nonneg_left (prediction_sub_le_of_integrable hr hu.1 hv.1
    (hu.integrable _) (hv.integrable _)) (by positivity)

def variation (C H : ℝ) := 40*C*H * (1+H*(C*2))

theorem adjacent (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hl : 1 ≤ l) (hR : l ≤ R) (hS : R ≤ S) (hd : S ≤ 2*R)
    (hf : IsBoundedObservable (X 0)) (hs : DependsOn (X 0) (box l : Set Site))
    (hb : Fit ν α X l R b W) (hc : Fit ν α X l S c W) :
    |b-c| * leg ν l ≤ variation C H * W * gain α l R := by
  have hC := a.constant_pos
  have hw := (mul_nonneg (abs_nonneg _) (leg_pos a.free _).le).trans hb.1
  have hr := hl.trans hR
  have ht := hr.trans hS
  have hsr : (S:ℝ)/R ≤ 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast hd)
  have hsp : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  have h1 := prediction_compare hH hp hr hS (hf.sub (hsp.smul b)) (spin_support hs hR b 0)
  have h2 := (price_shift a hl hr hS).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr hC.le)
      (price_pos a.free α hl ht).le)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left
    ((hb.2 0).trans (mul_le_mul_of_nonneg_left h2 hw)) hH.le)
  have h4 : |b-c| * leg ν S ≤ variation C H * W * price ν α l S :=
    (separation a hH hp ht hf b c).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hc.2 0) h3) (by positivity)).trans_eq
        (by unfold variation; ring))
  have hv : 0 ≤ variation C H := by unfold variation; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gain_mono a.pos l hr hS) (mul_nonneg hv hw))
  have h₁ := leg_pos a.free l
  have h₂ := leg_pos a.free S
  rw [price] at h4
  field_simp at h4 ⊢
  linarith only [h4]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
