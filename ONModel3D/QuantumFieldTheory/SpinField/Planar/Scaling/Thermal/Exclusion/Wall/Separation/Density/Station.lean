module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.MovedWeak

/-! Recenter the two translated sources at the upper point.
The exterior reading stays fixed, while the magnetic score moves
away from the cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell.Slide
open QFTInfra.LatticeMaximalCorrelation (shift_shift shift_zero)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)

/-- Keep the upper insertion at its original center. -/
def cluster (k : Fin 3) (P : Pair) (s t : ℕ) : Reading :=
  shift (Pi.single k (s:ℤ) - Pi.single k (t:ℤ)) P.Y * ⇑P.X

def off (k : Fin 3) (t : ℕ) (v : Site) : Site := v - Pi.single k (t:ℤ)

theorem bounded_cluster (k : Fin 3) (P : Pair) (s t : ℕ) :
    IsBoundedObservable (cluster k P s t) :=
  (bounded_shift (.of_continuous P.Y.continuous) _).mul (.of_continuous P.X.continuous)

theorem shift_on {D E : Set Site} {A : Reading} (hs : DependsOn A D)
    {v : Site} (hm : ∀ x ∈ D, v + x ∈ E) : DependsOn (shift v A) E :=
  fun _ _ he => hs (fun x hx => he _ (hm x hx))

private theorem shift_product (v : Site) (X Y : Reading) :
    shift v (X * Y) = shift v X * shift v Y := rfl

theorem station (k : Fin 3) (P : Pair) (s t : ℕ) (v : Site) {A W : Reading}
    (ha : Valid A) (hw : IsBoundedObservable W) :
    moved (freeState betaChi) k P.Y (shift v A) P.X W s t =
      ∫ σ, cluster k P s t σ * ((shift (off k t v) A * W) σ) ∂vacuum := by
  have hu := (reflected free_at_chi).1
  have hb : IsBoundedObservable (shift (off k t v) A * W) :=
    (bounded_shift (show IsBoundedObservable A from ⟨ha.1,1,ha.abs⟩) _).mul hw
  change _ = raw (freeState betaChi) _ _
  rw [← raw_shift hu (bounded_cluster k P s t) hb (Pi.single k (t:ℤ))]
  simp only [cluster,shift_product,shift_shift,off,moved,push,add_sub_cancel]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.mul_apply]
  ring

theorem cluster_on {r : ℕ} {B : ℝ} {u v : Site} {P : Pair} {K : Set Site}
    (hl : AtSite r B u P.Y) (hu : AtSite r B v P.X) {k : Fin 3} {s t : ℕ}
    (hx : ∀ x ∈ (box r : Set Site), (Pi.single k (s:ℤ) - Pi.single k (t:ℤ)) + u + x ∈ K)
    (hy : ∀ x ∈ (box r : Set Site), v + x ∈ K) :
    DependsOn (cluster k P s t) K := by
  obtain ⟨U,_,h₁,_,he⟩ := hl
  obtain ⟨V,_,h₂,_,hf⟩ := hu
  rw [cluster,he,hf,shift_shift]
  exact fun _ _ h => congrArg₂ (· * ·) (shift_on h₁ hx h) (shift_on h₂ hy h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
