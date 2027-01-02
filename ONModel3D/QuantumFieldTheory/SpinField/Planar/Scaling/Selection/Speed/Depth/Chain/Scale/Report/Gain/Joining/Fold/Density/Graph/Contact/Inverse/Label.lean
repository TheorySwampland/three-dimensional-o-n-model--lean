module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Border

/-! Transport the estimate from the product of template and color spaces to the actual sum-indexed observation. The two norms coincide exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network.Flow
open Channel (rest)
open scoped InnerProductSpace Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {N : K →L[ℝ] W} {q : ℝ}

open Exterior (Rated)

variable {κ : Type} [Fintype κ]

local notation "A₀" => κ → ℝ
local notation "B₀" => Fin 2 → ℝ
local notation "P₀" => (κ → ℝ) × (Fin 2 → ℝ)
local notation "X₀" => (κ ⊕ Fin 2) → ℝ

def pair : (X₀) →L[ℝ] P₀ :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i)).prod
    (ContinuousLinearMap.pi fun d => ContinuousLinearMap.proj (.inr d))

def label : P₀ →L[ℝ] X₀ :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (A₀) (B₀)))
    (fun d => (ContinuousLinearMap.proj d).comp (ContinuousLinearMap.snd ℝ (A₀) (B₀))))

omit [Fintype κ] in
theorem pair_label (u : P₀) : pair (label u) = u := rfl

omit [Fintype κ] in
theorem label_pair (x : X₀) : label (pair x) = x := by
  funext i
  cases i <;> rfl

theorem pair_norm (x : X₀) : ‖pair x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm x (.inl i)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun d =>
      norm_le_pi_norm x (.inr d))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  rintro (i|d)
  · exact (norm_le_pi_norm (pair x).1 i).trans (norm_fst_le _)
  · exact (norm_le_pi_norm (pair x).2 d).trans (norm_snd_le _)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {σ : ℕ → ℤ} {γ C : ℝ}

def labeled (A : ℕ → P₀ →L[ℝ] P₀) (j : ℕ) : (X₀) →L[ℝ] X₀ :=
  label.comp ((A j).comp pair)

theorem solved {A : ℕ → ((κ → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ((κ → ℝ) × (Fin 2 → ℝ))}
    {Y Z : ℤ → (κ ⊕ Fin 2) → ℝ}
    (h : Laurent.Solves σ A (pair ∘ Y) (pair ∘ Z)) :
    Laurent.Solves σ (labeled A) Y Z := by
  intro n
  rw [← label_pair (Z n)]
  exact label.hasSum (h n)

theorem labeled_bound {A : ℕ → ((κ → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ((κ → ℝ) × (Fin 2 → ℝ))}
    (hb : Laurent.Bound σ A γ C) : Laurent.Bound σ (labeled A) γ C := by
  intro Y Z U B hy hz h n
  have hp {u : ℤ → (X₀)} {r : ℝ} (h : Rated γ u r) : Rated γ (pair ∘ u) r := by
    intro m
    rw [Function.comp_apply,pair_norm]
    exact h m
  have he : Laurent.Solves σ A (pair ∘ Y) (pair ∘ Z) := by
    intro m
    exact (pair.hasSum (h m)).congr_fun fun _ => rfl
  have hv := hb (hp hy) (hp hz) he n
  rwa [Function.comp_apply,pair_norm] at hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
