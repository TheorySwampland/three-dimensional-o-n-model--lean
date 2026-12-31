module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Compatibility
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Scale
import Mathlib.Tactic.Positivity

/-! Identify the analytic tensor with the limit of placed
stress tables, keeping the other insertions fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction renaming scaled → scaledTemplate
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

open Selection.Network.Mobius.Table (monic sample sample_add sample_smul sample_zero sample_push
  place Clean clean_induction word)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {n : ℕ} {y : Point 2} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {ξ τ : ℕ → Point 2 → Site} {U : Set (Point 2)} {Δ : ℝ}

variable (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol)

theorem local_value (hp : approaches u t p z)
    (hz : Function.Injective (Fin.cons y z)) (i j : Fin 3) :
    Tendsto (fun k => observe g X v p (fun a x => g.cell a y + g.cell a x)
      (scaledTemplate K.Δ (size k) (K.table i j)) (step k)) (filter u)
      (𝓝 (field K hx v z y i j)) := by
  have hl := moving K hx v hz (p := p ∘ step) (w := fun k => g.cell (step k) y)
    ((show Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ p i) u (𝓝 z) from hp).comp step_limit) ((cell_limit g y).comp step_limit) i j
  refine hl.congr fun k => ?_
  simp only [product, Transfer.productWord, list, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, observe, Gap.pairing, Transfer.group, tensor, Function.comp_apply]
  rfl

theorem clearance (hz : Function.Injective (Fin.cons y z)) :
    ∃ r > (0:ℝ), ∀ x ∈ Metric.ball (0:Point 2) r, ∀ i, x + y ≠ z i := by
  have hd : ∀ᶠ x : Point 2 in 𝓝 0, ∀ i, x + y ≠ z i := by
    refine eventually_all.mpr fun i => ?_
    have h₀ : (0:Point 2) + y ≠ z i := by
      rw [zero_add]
      exact fun h => (Fin.cons_injective_iff.mp hz).1 ⟨i,h.symm⟩
    exact (continuousAt_id.add continuousAt_const).eventually_ne h₀
  exact Metric.mem_nhds_iff.mp hd

theorem placed_limit (A : Table u ν t X) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hp : approaches u t p z) (hz : Function.Injective (Fin.cons y z)) (i j : Fin 3) :
    Tendsto (fun k => observe g X v p g.cell
      (place y (scaledTemplate K.Δ (size k) (K.table i j))) (step k)) (filter u)
      (𝓝 (field K hx v z y i j)) := by
  let ξ := fun i x => g.cell i (x+y)
  let τ := fun i x => g.cell i y + g.cell i x
  let Z := fun e => scaledTemplate K.Δ e (K.table i j)
  obtain ⟨r,hr,hy⟩ := clearance hz
  have hξ (x) : Tendsto (fun n => Stress.position (mesh (terminal (t n))) (ξ n x)) u
      (𝓝 (x+y)) := cell_limit g _
  have hτ (x) : Tendsto (fun n => Stress.position (mesh (terminal (t n))) (τ n x)) u
      (𝓝 (x+y)) := by
    refine ((cell_limit g x).add (cell_limit g y)).congr fun n => ?_
    funext l
    simp [τ,Stress.position,mul_add,add_comm]
  have hd : Tendsto (fun k => (observe g X v p ξ (Z (size k)) -
      observe g X v p τ (Z (size k))) (step k)) (filter u) (𝓝 0) := by
    refine limit (f := fun e => observe g X v p ξ (Z e) - observe g X v p τ (Z e))
      ?_ (tendsto_const_nhds (x := (0:ℝ)))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with e he
    exact compatibility g A v hx hP K.scales (Fin.cons_injective_iff.mp hz).2 hp
      (scaled_ball K.templates i j he.1 (by linarith only [he.2] : 2*e < r)) hy hξ hτ
  have hl := hd.add (local_value K hx v hp hz i j)
  rw [zero_add] at hl
  refine hl.congr fun k => ?_
  change (observe g X v p ξ (Z (size k)) (step k) -
    observe g X v p τ (Z (size k)) (step k)) + observe g X v p τ (Z (size k)) (step k) = _
  rw [sub_add_cancel]
  simp only [observe,Grid.read,place,sample_push]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
