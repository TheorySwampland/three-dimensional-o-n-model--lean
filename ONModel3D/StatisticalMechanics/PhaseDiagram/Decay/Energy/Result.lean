module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Coercive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.AngleMode
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Reflect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Summable

/-! Summable/laplacian.md (1): in every boundary state the twice inserted
two-point function has a summable dyadic energy on the axis and an absolutely
summable second moment. The number of components is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory
open Radial (rad lap square excess Coercive)

/-- The spherical mean of a homogeneous reflection positive kernel. -/
theorem rigid : Rigid := rigid_of_modes fun _ h => modes h

theorem Base.coercive {G : Site → ℝ} (h : Base 0 G) {C : ℝ}
    (hC : ∀ t : ℕ, 1 ≤ t → G (Decay.axis t) ≤ C / t) : Coercive G := by
  obtain ⟨A,hA⟩ := h.inserted_bound hC
  exact coercive_of rigid h.inserted.reflective ⟨A,fun t ht => hA t (by omega)⟩
    ⟨16,fun x k hx => h.inserted.slope le_rfl x k hx⟩
    (fun t ht => h.inserted.axis_nonneg (by omega))
    (fun s t hs hst => h.inserted.axis_antitone (by omega) hst)
    (fun x hx => h.inserted.dominated (by omega))

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The energies in the normalization of arrival/radial.md. -/
theorem summable_energy (h : Threshold.BoundaryState β ν) (i j : Fin N) :
    Summable (excess (charge i j 1 ν)) :=
  (base h i j).summable_excess (fun _ => infrared h i j)
    ((base h i j).coercive fun _ => infrared h i j)

/-- The first sum of summable/laplacian.md (1). -/
theorem summable_dyadic (h : Threshold.BoundaryState β ν) (i j : Fin N) :
    Summable fun l : ℕ => 32^l * lap (lap (charge i j 1 ν)) (axis (2^l)) :=
  (base h i j).summable_axis (fun _ => infrared h i j)
    ((base h i j).coercive fun _ => infrared h i j)

/-- The second sum of summable/laplacian.md (1). -/
theorem summable_absolute (h : Threshold.BoundaryState β ν) (i j : Fin N) :
    Summable fun x : Site => (1 + square x) * |lap (lap (charge i j 1 ν)) x| :=
  (base h i j).summable_moment (fun _ => infrared h i j)
    ((base h i j).coercive fun _ => infrared h i j)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
