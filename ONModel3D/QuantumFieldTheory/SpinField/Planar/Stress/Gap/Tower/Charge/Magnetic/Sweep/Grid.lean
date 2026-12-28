module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Action

/-!
# The exterior point and the cells of a rotation contour

Hold one insertion at the origin and sample its spectator at unit height.
The shell quadrature uses a finite type of cells at each spacing, indexed
independently of the fixed set of nine tensor components.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Sweep

open Visitor (unitShell)
open Visitor.Global (window)
open WardFlux.Single (Killing)

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {κ τ : Fin 3 × Fin 3 → ι} {y : ι} {A : Point 2 → Tensor}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r δ : ℝ}

def remote (N : ℕ) : Site := Stencil.site (mesh N) (axis 2)

theorem remote_limit (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => position (mesh (n j)) (remote (n j))) atTop (𝓝 (axis 2)) :=
  Stencil.tendsto_site (mesh_vanishing.comp hn) tendsto_const_nhds

theorem apart (hn : Tendsto n atTop atTop) (hr : 0 < r) (hr' : r < 1/16) :
    ∀ᶠ j in atTop, ∀ x ∈ Flux.nodes r (n j),
      Construction.Apart ![0,x,remote (n j)] (Flux.inner r (n j)) := by
  have he := (remote_limit hn).norm
  rw [Visitor.axis_norm] at he
  have hi := PointSource.fraction_limit hn (by positivity : 0 < r/128)
  have ho := PointSource.fraction_limit hn hr
  have hb := ((hi.const_mul 16).add (ho.const_mul 4)).eventually_lt he (by linarith)
  filter_upwards [hb] with j hj x hx
  obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
  let w := remote (n j)
  let d := Flux.inner r (n j)
  have hw : 16 * (d : ℝ) + 4 * (⌊r * n j⌋₊ : ℝ) < ‖w‖ := by
    apply lt_of_mul_lt_mul_left _ (mesh (n j)).property.le
    rw [mul_add, mul_left_comm _ 16, mul_left_comm _ 4]
    rw [Infinity.site_norm] at hj
    exact hj
  have hx' := mem_box_norm.mp hx₁
  rw [Nat.cast_mul, Nat.cast_ofNat] at hx'
  have hz : 16 * (d : ℝ) < ‖x‖ := by
    change 20 * (d : ℝ) < ‖x‖ at hx₂
    linarith
  have hw' : 16 * (d : ℝ) < ‖w‖ := by linarith [norm_nonneg x]
  have hd : 16 * (d : ℝ) < dist x w := by
    linarith [norm_sub_norm_le w x, dist_comm x w, dist_eq_norm w x]
  have hd' : 16 * (d : ℝ) < dist w x := by rwa [dist_comm]
  change Construction.Apart ![0,x,w] d
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | exact (hab rfl).elim
    | simpa using hz
    | simpa using hw'
    | exact hd
    | exact hd'

abbrev Face := Fin 3 × Fin 3
abbrev Cell (r : ℝ) (N : ℕ) := Face × ↥(Flux.nodes r N)

def cell (r : ℝ) (N : ℕ) : Fin (Fintype.card (Cell r N)) ≃ Cell r N :=
  (Fintype.equivFin _).symm

theorem sum_cells (r : ℝ) (N : ℕ) (f : Fin 3 → Fin 3 → Site → ℝ) :
    (∑ i, f (cell r N i).1.1 (cell r N i).1.2 (cell r N i).2.val) =
      ∑ a, ∑ b, ∑ x ∈ Flux.nodes r N, f a b x := by
  refine ((cell r N).sum_comp (fun z => f z.1.1 z.1.2 z.2.val)).trans ?_
  simp only [Fintype.sum_prod_type, Finset.sum_coe_sort]

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
