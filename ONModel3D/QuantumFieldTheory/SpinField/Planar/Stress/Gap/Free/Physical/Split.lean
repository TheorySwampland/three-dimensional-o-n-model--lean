module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Reorder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Smooth

/-! # Separating a pair from a pulled-back magnetic word -/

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

open Motion (weights)
open Reading (correl labels place)

def tail (i : Fin m) (a : Fin m → Space) : Config 2 m :=
  Function.update (fun j => center (a j).ofLp) i e₂

def letters (l : Fin m → Fin 2) (i : Fin m) (y : E) : Fin m → F.Label :=
  Function.update (F.spin ∘ l) i (F.point y)

/-- The point arguments are both allowed to be unprojected. -/
def entry (l : Fin m → Fin 2) (i : Fin m) (x y : E) (a : Fin m → Space) : ℝ :=
  F.kernel (2+m) (Fin.append ![F.point x,F.spin (l i)] (letters F l i y))
    (Fin.append (positions (a i).ofLp) (tail i a))

theorem image_axis : PointSource.image (1/2) = e₂ :=
  point_injective (point_image.trans point_axis.symm)

theorem value_split (l : Fin m → Fin 2) (i : Fin m) (x y : P.carrier)
    {a : Fin m → Space} (ha : Motion.Admissible p₀ a) :
    value F l x y a = weights p₀ Δ a * entry F l i x y a := by
  rw [value,Motion.pull,correl,← F.joint.permute F.readings.growing _
    (Reading.injective_motion ha) (order i),labels,place,reorder,reorder,image_axis]
  rfl

theorem pair_admissible (hv : Good v) (hw : Good w) :
    Motion.Admissible p₀ ![point v,point (inversion w)] := by
  have he := inversion_outer hw
  have hn : point v ≠ point (inversion w) := by
    intro h
    have h₁ := hv.2
    rw [point_injective h] at h₁
    exact (lt_irrefl _ (he.trans h₁))
  refine ⟨Matrix.injective_pair_iff_ne.mpr hn,?_,?_⟩
  · intro i
    fin_cases i
    · exact fun h => hv.1 (point_injective h)
    · exact norm_pos_iff.mp ((norm_point (inversion w)).symm ▸ (zero_lt_one.trans he))
  intro i
  fin_cases i
  · exact inner_pole hv
  · exact outer_pole he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
