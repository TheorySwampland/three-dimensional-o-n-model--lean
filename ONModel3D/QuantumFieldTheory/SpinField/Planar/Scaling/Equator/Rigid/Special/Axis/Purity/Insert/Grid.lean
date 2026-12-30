module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A grid for evaluating magnetic tables as operators in the physical
space. The sampling sites may be chosen independently of the wall radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit Measured normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

abbrev Location := QFTInfra.Foundation.Point 2

variable {ν : ProbabilityMeasure Config}

/-- A sequence of spacings realizing the law, with its physical scale. -/
structure Grid (hν : IsFreeBoundaryState betaChi ν) (U : Ultrafilter ℕ) (t : ℕ → ℝ) where
  F : LatticeFamily
  p : RealTest
  Q : FieldLaw 2
  a : ℕ → Spacing
  raw : IsRawField F
  probe : p ≠ 0
  measured : Measured ν F p
  vanishing : Vanishing a
  limit : Tendsto (fun i => law ν F (probeUnit ν F p) (a i)) atTop (𝓝 Q)
  scale : ∀ i, (a i).val = (Real.exp (t i))⁻¹
  speed : Tendsto t atTop atTop
  large : (U : Filter ℕ) ≤ atTop

namespace Grid

variable {hν : IsFreeBoundaryState betaChi ν} {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (g : Grid hν U t)

theorem cluster : g.Q ∈ clusterLaws ν g.F g.p := ⟨g.a,g.vanishing,g.limit⟩

def cell (i : ℕ) : Location → Site := Collision.cell (g.a i)

/-- A choice of sites tending to each point. -/
def Follows (π : ℕ → Location → Site) : Prop := Tracks g.a π Set.univ

theorem follows_cell : g.Follows g.cell := tracks_cell g.vanishing _

theorem tends (g : Grid hν U t) : Tendsto t U atTop := g.speed.mono_left g.large

variable {π : ℕ → Location → Site} {Z : Table} {ρ δ M : ℝ}

def mesh (hπ : g.Follows π) (hρ : 0 ≤ ρ) : Mesh ν g.F g.p g.Q ρ where
  spacing := g.a
  radius i := ⌊ρ * Real.exp (t i)⌋₊
  site := π
  vanishing := g.vanishing
  law := g.limit
  scale := by
    refine (tendsto_const_nhds (x := ρ)).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) g.vanishing
    have hi := (g.a i).property
    have h₁ := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hρ hi.le)) hi.le
    have h₂ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (ρ / (g.a i).val)) hi
    rw [mul_div_cancel₀ ρ hi.ne'] at h₁ h₂
    rw [show ρ / (g.a i).val = ρ * Real.exp (t i) by rw [g.scale,div_inv_eq_mul]] at h₁ h₂
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [h₁,h₂,hi]
  tracks := hπ

def read (π : ℕ → Location → Site) (Z : Table) (i : ℕ) : Observable :=
  sample (axialUnit hν (g.a i)).val (π i) Z

theorem bounded (π : ℕ → Location → Site) (Z : Table) (i : ℕ) : IsBoundedObservable (g.read π Z i) :=
  sample_bounded _ _ _

theorem inside (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ)) :
    ∀ᶠ i in U, DependsOn (g.read π Z i) (box ⌊ρ * Real.exp (t i)⌋₊ : Set Site) :=
  ((g.mesh hπ hρ).inside (hν := hν) hZ).filter_mono g.large

theorem price (hπ : g.Follows π) (hρ : 0 ≤ ρ) (h : Table.Priced hν g.F g.p g.Q Z ρ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, prediction (g.read π Z i) ⌊ρ * Real.exp (t i)⌋₊ ≤ M + ε :=
  (h (g.mesh hπ hρ) ε hε).filter_mono g.large

open scoped Classical in
/-- Keep the sampled table once it lies in its prescribed box. -/
def point (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ)) : Point U t ρ where
  read i := if DependsOn (g.read π Z i) (box ⌊ρ * Real.exp (t i)⌋₊ : Set Site) then g.read π Z i else 0
  radius i := ⌊ρ * Real.exp (t i)⌋₊
  bounded i := by
    split
    · exact g.bounded π Z i
    · exact .of_continuous continuous_const
  depends i := by
    split
    · assumption
    · exact fun _ _ _ => rfl
  size := .of_forall fun _ => Nat.floor_le (by positivity)
  price δ hδ := by
    have hd := hρ.trans_lt hδ
    obtain ⟨M,hM⟩ := priced hν g.raw g.probe g.cluster hd (clean_mono (ball_subset_ball hδ.le) hZ)
    refine ⟨M+1,?_⟩
    filter_upwards [g.inside hπ hρ hZ,g.price hπ hd.le hM one_pos] with i hi hm
    rwa [ite_eq_left hi]

theorem point_read (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ)) :
    ∀ᶠ i in U, (g.point hπ hρ hZ).read i = g.read π Z i :=
  (g.inside hπ hρ hZ).mono fun _ hi => ite_eq_left hi

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
