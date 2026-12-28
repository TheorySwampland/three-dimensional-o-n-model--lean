module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Split

/-!
# Gram entries under spherical inversion

The second tower label is physically reflected before projection
onto the quotient. Centered spin observables are unchanged by this
reflection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

theorem mirror_word (c : Fin 2) (x y : P.carrier) {q : Config 2 4}
    (hq : Function.Injective q) :
    F.kernel 4 (Fin.append ![F.point x,F.spin c] (F.mirror ∘ ![F.point y,F.spin c])) q =
      F.kernel 4 (Fin.append ![F.point x,F.spin c]
        (letters F (fun _ : Fin 2 => c) 0 (F.symmetry.rotate (Tower.Motion.coord 2) y))) q := by
  let u := F.symmetry.act (Tower.Motion.coord 2) y
  let l := Fin.append ![F.point x,F.spin c] (F.mirror ∘ ![F.point y,F.spin c])
  have hp := Tower.Charge.word_project F.readings F.joint F.degree F.point_eq l 2 hq u
  refine Eq.trans ?_ (Eq.trans hp ?_)
  · refine source_eq F.joint F.readings.growing hq fun i => ?_
    fin_cases i
    · rfl
    · rfl
    · exact point_mirror F y
    · rfl
  refine source_eq F.joint F.readings.growing hq fun i => ?_
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact spin_mirror F c

theorem gram_pair (c : Fin 2) (x y : P.carrier) (hv : Good v) (hw : Good w) :
    gram F.kernel F.mirror (pairRow F c x hv) (pairRow F c y hw) =
      entry F (fun _ : Fin 2 => c) 0 x (F.symmetry.rotate (Tower.Motion.coord 2) y)
        ![point v,point (inversion w)] := by
  have ht : tail (0 : Fin 2) ![point v,point (inversion w)] = flip ∘ ![0,center w] := by
    funext i
    fin_cases i
    · exact flip_zero.symm
    · exact center_inversion hw
  rw [entry,ht]
  exact mirror_word F c x y (joint (pairRow F c x hv) (pairRow F c y hw))

theorem inner_value (c : Fin 2) (x y : P.carrier) (hv : Good v) (hw : Good w) :
    ⟪(sectionMap F c).val x v,(sectionMap F c).val y w⟫_ℝ = radius w ^ (-2*Δ) *
      value F (fun _ : Fin 2 => c) x (F.symmetry.rotate (Tower.Motion.coord 2) y)
        ![point v,point (inversion w)] := by
  change ⟪raw F c x v,raw F c y w⟫_ℝ = _
  rw [raw_good F c x hv,raw_good F c y hw,real_inner_smul_left,real_inner_smul_right,
    inner_vector,gram_pair F c x y hv hw,value_split F _ 0 _ _ (pair_admissible hv hw)]
  have he : Motion.weights p₀ Δ ![point v,point (inversion w)] =
      scale Δ v * scale Δ (inversion w) := by
    rw [Motion.weights,Fin.prod_univ_two]
    rfl
  rw [he,← scale_inversion hw Δ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
