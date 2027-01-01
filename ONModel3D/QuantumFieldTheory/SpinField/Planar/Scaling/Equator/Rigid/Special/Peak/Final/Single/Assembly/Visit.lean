module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Assembly.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Slice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At every admissible visit beyond a common depth the real panel is available for every aperture of the angular derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open Equator.Quiet.Profile.Insertion (Frame Rate Edge rate edge pricing)
open Source.Insertion (drift)
open Source.Representation.Wall (width δ μ)
variable {s : Schedule ν B} {n m k : ℕ} {J R V c : ℝ}

open Peak (Sample)
open Peak.Curvature
variable {o : Scene hν hS hp} {w : Window}


theorem assembly {Z : Model ν (B+1) o.initial.g.cost}
    (h : Z.Terms K R A) {r : Rates} (hr : o.Room r (1/8) 1)
    {z : Sample} (hγ : 0 < γ)
    (ht : Z.Late K R A r.b r.b₂ γ (o.depth z.L z.R z.j))
    (hm : o.depth z.L z.R z.j ≤ z.j)
    (h₁ : z.ν ∈ Icc (0:ℝ) γ) (h₂ : z.ν ≤ Z.base.σ/2)
    (hc : Counted (o.frame r z.L z.R z.j) (o.depth z.L z.R z.j) (o.size z) γ)
    (hs : Source.Cloud.Slice (o.frame r z.L z.R z.j) o.initial.g.cost (o.size z) z.ν
      (o.initial.g.c*o.depth z.L z.R z.j) (o.window r z.L z.R z.j).v) :
    Active o r γ K R A Z z := by
  let F := o.frame r z.L z.R z.j
  let w := o.window r z.L z.R z.j
  have h₃ := ht.mesh F hm rfl
  have hv : w.v^(-z.ν) ≤ exp (γ*o.depth z.L z.R z.j) :=
    Model.power ht.time (by linarith only [hr.exponent.2] : r.b ≤ 1) h₁.1 h₁.2
  have hu : w.u^(-γ) ≤ exp (γ*o.depth z.L z.R z.j) :=
    Model.power ht.time (by linarith only [hr.exponent.2,hr.outer.2,hr.inner.2] :
      r.b₂ ≤ 1) hγ.le le_rfl
  obtain ⟨N,hN,hN',hn⟩ := ht.tests
  exact ⟨ht.time,N,Model.panel (w := w) h₃ hs h₁.1 h₂ hv
    (mul_nonneg hγ.le ht.time) (exp_pos _) hc h.large ht.budget ht.allow
    hN hN' hn ht.shift hγ h₁.2 hu⟩

theorem panels (o : Scene hν hS hp) (hb : 1 ≤ B) (hk : 1 ≤ K) : Panels o B K := by
  obtain ⟨Z⟩ := model hν (show 0 ≤ B+1 by linarith only [hb]) o.initial.g.cost
  obtain ⟨R,hR,A,hA,h⟩ := Z.terms hk
  refine ⟨Z,R,hR,A,hA,fun r hr γ hγ => ?_⟩
  obtain ⟨η,hη,N,hc⟩ := counted o hγ
  obtain ⟨δ,hδ,L,hs⟩ := o.slice r hr.exponent.1 hr.width
  have hd : 4*r.b₂ ≤ r.b := by linarith only [hr.outer.2,hr.inner.2,hr.outer.1]
  apply o.deep
  intro z hz ht hv
  have hm := tendsto_atStep hz ht
  filter_upwards [hm.eventually (h.late hr.exponent hr.inner.1 hd hγ),
    hv.eventually_le_const hγ,hv.eventually_le_const (half_pos Z.base.exponent.1),
    ht.eventually_ge_atTop N,ht.eventually_ge_atTop L,hv.eventually_le_const hη,
    hv.eventually_le_const hδ] with i hi hq h₂ h₁ h₃ h₄ h₅
  have hm' : o.depth (z i).L (z i).R (z i).j ≤ (z i).j :=
    (min_le_right ..).trans ((min_le_left ..).trans (sub_le_self _ (hz i).2.2.1))
  have hx : o.Valid (z i) := Scene.valid (s := o) (hz i)
  exact assembly h hr hγ hi hm' ⟨hx.1.1.le,hq⟩ h₂ (hc _ hx h₁ h₄ r) (hs _ hx h₃ h₅)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
