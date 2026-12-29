module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling

/-! Along a nonzero magnetic cluster law, arbitrary converging
sequences of face positions give strong convergence of the interior
and exterior magnetic projections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info info_le info_mono)
open Block.Placement (inside outside)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {u v : Point 2} (hw : ∀ j, u j < v j)
    {U V : ℕ → Point 2} {r : ℕ → ℝ}

open Block.Unit (Rectangular Moving)

include hw in
theorem width (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v)) :
    ∀ᶠ n in atTop, ∀ j, U n j < V n j :=
  eventually_all.mpr fun j => (tendsto_pi_nhds.mp hu j).eventually_lt
    (tendsto_pi_nhds.mp hv j) (hw j)

include hν hS ha h hμ

theorem moving {D : ℕ → Set (Point 2)} {E : Set (Point 2)}
    (hr : ∀ᶠ n in atTop, Rectangular (D n))
    (hm : ∀ b : ℕ → Spacing, Vanishing b → Moving E b (fun n => location (b n) ⁻¹' D n)) :
    ProjectionLimit μ.toMeasure (fun n => info (D n)) (info E) := by
  obtain ⟨ρ,hρ,π,G,hp,hl,hG,hg,ht⟩ := Block.Coupling.exists_coupling hS h
  intro X hX
  obtain ⟨Z,hZ,hx⟩ := Approximation.exists_sequence hS h hp hl hG hg ht hX
  exact diagonal hν hS ha h hμ hp hl hG hg ht hr hm hX hZ hx

include hw

theorem moving_inside (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v)) :
    ProjectionLimit μ.toMeasure (fun n => info (inside (U n) (V n))) (info (inside u v)) :=
  moving hν hS ha h hμ ((width hw hu hv).mono fun n hn => ⟨U n,V n,hn,.inl rfl⟩)
    (fun _ hb => Mesh.inside hb hw hu hv)

theorem moving_outside (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v)) :
    ProjectionLimit μ.toMeasure (fun n => info (outside (U n) (V n))) (info (outside u v)) :=
  moving hν hS ha h hμ ((width hw hu hv).mono fun n hn => ⟨U n,V n,hn,.inr rfl⟩)
    (fun _ hb => Mesh.outside hb hw hu hv)

theorem inside_limit (hr : Tendsto r atTop (𝓝 0)) :
    ProjectionLimit μ.toMeasure (fun n => info (insideAt u v (r n))) (info (inside u v)) := by
  refine moving_inside (U := fun n j => u j + r n) (V := fun n j => v j - r n)
    hν hS ha h hμ hw (tendsto_pi_nhds.mpr fun j => ?_) (tendsto_pi_nhds.mpr fun j => ?_)
  · simpa only [add_zero] using hr.const_add (u j)
  simpa only [sub_zero] using hr.const_sub (v j)

theorem outside_limit (hr : Tendsto r atTop (𝓝 0)) :
    ProjectionLimit μ.toMeasure (fun n => info (outsideAt u v (r n))) (info (outside u v)) := by
  refine moving_outside (U := fun n j => u j - r n) (V := fun n j => v j + r n)
    hν hS ha h hμ hw (tendsto_pi_nhds.mpr fun j => ?_) (tendsto_pi_nhds.mpr fun j => ?_)
  · simpa only [sub_zero] using hr.const_sub (u j)
  simpa only [add_zero] using hr.const_add (v j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
