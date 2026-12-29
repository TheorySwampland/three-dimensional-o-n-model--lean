module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! At a magnetic cluster the common contact can be eliminated without
extracting a limit for it. This works for every separated test on the
same realizing sequence of physical lattice measurements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Cover
open Discrete.Common (TensorWindow)
open Discrete.Change.Coarse (trajectory)
open Trace (Motion)
open Speed (spacing error)
open Peak.Wall (Template Table)
open scoped Topology

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {k : ℕ}
    {α κ A D ξ σ t₀ K : ℝ} {t : ℕ → ℝ}

open Critical.Interaction
open Trace.Source.Local.Report
open Mesh
open Mesh.Root (Nets)

variable {p : RealTest} {μ : FieldLaw 2} {β : ℝ} {P : ℕ → ℝ}

theorem determinants (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (ha : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : ∀ m, 1 ≤ P m)
    (hu : ∀ m, Discrete.Change.Rigid.More.Uniform m ν (Grid.Window.standard k hk) k D β (P m))
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ)
    {T : Template (Discrete.signal (trajectory ν k hk D α κ A))}
    (hw : Table (trajectory ν k hk D α κ A) T α κ ξ t₀ K)
    (hs : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ))
    (hv : ∀ u : ℝ, Tendsto
      (fun i => Discrete.signal (trajectory ν k hk D α κ A) (t i+u)) atTop (𝓝 0)) :
    ∀ i j : Separate.Test, 0 < i.n → 0 < j.n → determinant μ i j = 0 := by
  obtain ⟨c,hc'⟩ := sequence hν hS hk ha (zero_lt_one.trans hA).le ht hw one_pos hs hv
  have hmesh : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
  have hx := probe_limit_of_tendsto hν hS hp hmesh hl
  refine transfer hν hS hp hs hx (c := c) ?_
  intro i hn q
  obtain ⟨g,hg,hg',hi⟩ := fixed_radius ν i
  have hu' := transport_limit hν hS hk hc hr ha hA hsize hβ
    (zero_lt_one.trans_le (hP i.n)) hw.power hw.unit one_pos hw.room ht i hn (hu i.n)
    g hg hg' hi q
  have he := (hu'.comp (hs.comp second)).add (hc' i g hg hg' hi q)
  rw [add_zero] at he
  refine he.congr fun z => ?_
  dsimp only [Function.comp_apply]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
