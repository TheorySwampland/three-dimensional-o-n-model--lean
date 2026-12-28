module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Price

/-!
# Source bounds for each factor and mirror bounds for each product
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Mesh.Grid (centered)
open Displacement.Posterior (Local Source)

variable {p K B : ℝ}

structure Costs (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r : ℕ) (p K B : ℝ) : Prop where
  source : ∀ i : Fin 2, ∀ a : ℕ, a ≤ n →
    Source p K r (centered ν (signal ν r i a))
  single : ∀ i : Fin 2, ∀ a : ℕ, a ≤ n → ∀ s : ℕ, r ≤ s →
    mirror ν (centered ν (signal ν r i a)) s ≤ B * ((r:ℝ)/s)^p
  product : ∀ a b : ℕ, a ≤ n → b ≤ n → ∀ l s : ℕ, r+l ≤ s →
    mirror ν (centered ν (pair ν r l (2*a) (2*b))) s ≤ B * (((r+l:ℕ):ℝ)/s)^p

theorem costs (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : Shell.Detects ν) (hp : 0 < p) (hm : MomentRate ν p m) (n : ℕ) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ᶠ r : ℕ in atTop, Costs ν n r p K B := by
  have h₀ := fee_pos n m
  have h₁ := fee_pos n (2*m)
  let F := fee n m + 2 * fee n (2*m)
  have hF : 0 ≤ F := by unfold F; positivity
  obtain ⟨B,hB,hbound⟩ := hm F hF
  have h₂ := fee_pos n 12
  have hA : 0 ≤ 2^12 * (fee n 12 + (fee n 1)^12) := by positivity
  obtain ⟨K,hK,h⟩ := source_from_mirror hp ht hd hA hB
  refine ⟨K,B,hK,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r hr hs
  have hx (i : Fin 2) (a : ℕ) (ha : a ≤ n) (s : ℕ) (hl : r ≤ s) :
      mirror ν (centered ν (signal ν r i a)) s ≤ B * ((r:ℝ)/s)^p :=
    hbound r hs _ (signal_continuous ..) (signal_local ..).depends
      (window_internal ν r a i).signed
      ((signal_moment hν hs i a m).trans ((fee_le ha _).trans
        (le_add_of_nonneg_right (by positivity)))) s hl

  refine ⟨?_,hx,?_⟩
  · intro i a ha
    have hf := signal_local ν r i a
    have hc : Local r (centered ν (signal ν r i a)) :=
      ⟨hf.bounded.sub (.of_continuous continuous_const),
        fun _ _ e => congrArg (· - mean ν r i a) (hf.depends e)⟩
    exact hr _ hc (signal_center_moment hν hs i ha) (hx i a ha)
  · intro a b ha hb l s hl
    exact hbound (r+l) (by omega) _ (pair_continuous ..) (pair_local ..).depends
      (pair_internal ν r l a b).signed
      ((pair_moment hν hs l ha hb m).trans (le_add_of_nonneg_left h₀.le)) s hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
