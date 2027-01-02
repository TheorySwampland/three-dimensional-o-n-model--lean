module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Space

/-! Assemble the exterior equations as a single sequence of real matrices. The coefficient at time zero includes the normalization column and the first vacuum crown. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open scoped Classical

variable {κ : Type} [Fintype κ] {k : ℕ}
local notation "W₀" => (κ ⊕ Fin 1) → ℝ
local notation "K₀" => κ → ℝ
local notation "E₀" => Fin 1 → ℝ
local notation "End₀" => ((κ ⊕ Fin 1) → ℝ) →L[ℝ] (κ ⊕ Fin 1) → ℝ

def bottom : (W₀) →L[ℝ] E₀ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inr i)

def pedestal (N : (K₀) →L[ℝ] E₀) : End₀ :=
  inject.comp (top + (transpose N).comp bottom)

def crown : ((E₀) →L[ℝ] K₀) →L[ℝ] End₀ :=
  (ContinuousLinearMap.compL ℝ _ _ _ (vacuum (κ := κ))).comp
    (((ContinuousLinearMap.compL ℝ _ _ _).flip top).comp transpose)

def shift (k j : ℕ) : ℤ := ((k*j:ℕ):ℤ)

def sequence (N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ) (P : ℕ → (κ → ℝ) →L[ℝ] κ → ℝ)
    (B : ℕ → (Fin 1 → ℝ) →L[ℝ] κ → ℝ) (n : ℕ) : End₀ :=
  match n with
  | 0 => pedestal N + crown (B 0)
  | j+1 => crown (B (j+1)) - bridge (P j)

theorem sequence_top (N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ) (P : ℕ → (κ → ℝ) →L[ℝ] κ → ℝ)
    (B : ℕ → (Fin 1 → ℝ) →L[ℝ] κ → ℝ) (x : W₀) :
    top (sequence N P B 0 x) = top x + transpose N (bottom x) := by
  funext i
  change (top x + transpose N (bottom x)) i + 0 = _
  rw [add_zero]

theorem sequence_step (N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ) (P : ℕ → (κ → ℝ) →L[ℝ] κ → ℝ)
    (B : ℕ → (Fin 1 → ℝ) →L[ℝ] κ → ℝ) (j : ℕ) (x : W₀) :
    top (sequence N P B (j+1) x) = -(transpose (P j) (top x)) := by
  funext i
  change 0 - transpose (P j) (top x) i = -transpose (P j) (top x) i
  rw [zero_sub]

theorem sequence_bottom (N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ) (P : ℕ → (κ → ℝ) →L[ℝ] κ → ℝ)
    (B : ℕ → (Fin 1 → ℝ) →L[ℝ] κ → ℝ) (j : ℕ) (x : W₀) :
    bottom (sequence N P B j x) = transpose (B j) (top x) := by
  funext i
  cases j with
  | zero =>
    change 0 + transpose (B 0) (top x) i = _
    rw [zero_add]
  | succ j =>
    change transpose (B (j+1)) (top x) i - 0 = _
    rw [sub_zero]

variable {Y : ℤ → κ ⊕ Fin 1 → ℝ}

theorem top_equation (N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ) (P : ℕ → (κ → ℝ) →L[ℝ] κ → ℝ)
    (B : ℕ → (Fin 1 → ℝ) →L[ℝ] κ → ℝ) (n : ℤ)
    (h : HasSum (fun j => sequence N P B j (Y (n+shift k j))) 0) :
    HasSum (fun j : ℕ =>
      (form (top (Y (n+shift k (j+1))))).comp (P j))
      (form (top (Y n)) + (form (bottom (Y n))).comp N) := by
  have hs := ((hasSum_nat_add_iff' 1).mpr ((form.comp top).hasSum h)).neg
  rw [Finset.sum_range_one,map_zero,zero_sub,neg_neg,ContinuousLinearMap.comp_apply,
    sequence_top,map_add,form_transpose,show shift k 0 = 0 by simp [shift],add_zero] at hs
  refine hs.congr_fun fun j => ?_
  rw [ContinuousLinearMap.comp_apply,sequence_step,map_neg,neg_neg,form_transpose]

theorem bottom_equation (N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ) (P : ℕ → (κ → ℝ) →L[ℝ] κ → ℝ)
    (B : ℕ → (Fin 1 → ℝ) →L[ℝ] κ → ℝ) (n : ℤ)
    (h : HasSum (fun j => sequence N P B j (Y (n+shift k j))) 0) :
    HasSum (fun j : ℕ => (form (top (Y (n+shift k j)))).comp (B j)) 0 := by
  have hs := (form.comp bottom).hasSum h
  rw [map_zero] at hs
  refine hs.congr_fun fun j => ?_
  rw [ContinuousLinearMap.comp_apply,sequence_bottom,form_transpose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
