module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

/-! A reading translated below the origin plane and its mirror above
the plane give the same vector. Its norm can be estimated by an
ordinary first prediction on a box around the untranslated reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Stiffness.Markov (level lower upper mirror reindex)
open Detection.Positive.Transfer (plane)
open Detection.Mixing (borel borel_zero borel_norm bounded_square)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open scoped InnerProductSpace

variable {X W : Reading} {s r : ℕ}

def behind (s : ℕ) (X : Reading) : Reading :=
  X ∘ reindex (Detection.Positive.Transfer.move s).symm

def ahead (s : ℕ) (X : Reading) : Reading :=
  behind s X ∘ reindex (mirror 2 0)

theorem behind_bounded (hX : IsBoundedObservable X) (s : ℕ) :
    IsBoundedObservable (behind s X) := by
  obtain ⟨K,hK⟩ := hX.2
  exact ⟨hX.1.comp (reindex _).continuous.measurable,K,fun _ => hK _⟩

theorem ahead_bounded (hX : IsBoundedObservable X) (s : ℕ) :
    IsBoundedObservable (ahead s X) := by
  have hx := behind_bounded hX s
  obtain ⟨K,hK⟩ := hx.2
  exact ⟨hx.1.comp (reindex _).continuous.measurable,K,fun _ => hK _⟩

theorem behind_local (hd : DependsOn X (box r : Set Site)) (s : ℕ) :
    DependsOn (behind s X) (lower 2 ((r:ℤ) - s)) := by
  intro σ τ he
  apply hd
  intro x hx
  have ht := ((Pressure.box_mem_iff _ _).mp hx 2).2
  apply he ((Detection.Positive.Transfer.move s).symm x)
  change (Detection.Positive.Transfer.move s).symm x 2 ≤ _
  simp [Detection.Positive.Transfer.move]
  omega

theorem ahead_local (hd : DependsOn X (box r : Set Site)) (s : ℕ) :
    DependsOn (ahead s X) (upper 2 ((s:ℤ) - r)) := by
  intro σ τ he
  refine behind_local hd s fun x hx => he (mirror 2 0 x) ?_
  change _ ≤ mirror 2 0 x 2
  rw [Stiffness.Markov.mirror_apply]
  change x 2 ≤ (r:ℤ) - s at hx
  omega

theorem behind_ae (hX : IsBoundedObservable X) (s : ℕ) :
    ⇑(borel s X) =ᵐ[vacuum] predictOld (plane 0) (behind s X) :=
  (borel_zero hX s).trans (predicted (behind_bounded hX s) _)

theorem ahead_ae (hX : IsBoundedObservable X) (s : ℕ) :
    ⇑(borel s X) =ᵐ[vacuum] predictOld (plane 0) (ahead s X) := by
  have hh := Stiffness.Markov.given_mirror (i := 2) (c := 0)
    betaChi_pos Detection.Positive.Transfer.phase
    ((behind_bounded hX s).integrable Detection.Positive.Transfer.law)
  exact (borel_zero hX s).trans (hh.symm.trans (predicted (ahead_bounded hX s) _))

theorem ahead_square (hX : IsBoundedObservable X) (s : ℕ) :
    (∫ σ, predictOld (plane 0) (ahead s X) σ ^ 2 ∂vacuum) = ‖borel s X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ahead_ae hX s] with σ he
  rw [Real.inner_apply,he,sq]

theorem uniform_mirror (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {r s : ℕ}, 0 < r → 8*r < s → ∀ {X : Reading},
      IsBoundedObservable X → DependsOn X (box r : Set Site) → (∀ σ, 0 ≤ X σ) →
      ∀ W : Reading, TestBound W 1 →
      Integrable (fun σ => predictOld (plane 0) (fun τ => ahead s X τ * W τ) σ ^ 2) vacuum ∧
      (∫ σ, predictOld (plane 0) (fun τ => ahead s X τ * W τ) σ ^ 2 ∂vacuum) ≤
        (C * prediction X r)^2 := by
  obtain ⟨C,hC,h⟩ := Stress.Fixed.Shell.mirror_bound_of_twist free_at_chi ht
  refine ⟨C,hC,?_⟩
  intro r s hr hs X hX hd hp W hw
  obtain ⟨hi,he⟩ := tested_square (ahead_bounded hX s) (fun _ => hp _) hw (plane 0)
  rw [ahead_square hX] at he
  refine ⟨hi,he.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)⟩
  rw [borel_norm hX hd (by omega)]
  exact h r hr X hX.1 (bounded_square hX) hd s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
