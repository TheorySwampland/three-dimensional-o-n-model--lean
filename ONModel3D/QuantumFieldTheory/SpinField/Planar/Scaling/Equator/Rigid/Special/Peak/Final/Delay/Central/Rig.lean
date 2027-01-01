module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix the prediction, packing and sensor constants before choosing a radius
or an optical direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

structure Rig (ν : Construction.Mesh.Grid.Law) where
  B : ℝ
  large : 2 ≤ B
  price : Source.Lattice.scalePrice ν B
  V : Schedule ν B
  field : ℝ
  graph : Variation.Graph ν B field
  probe : ℝ
  nv : ℕ
  value : Gradient.Value ν B probe nv
  pack : ℝ
  np : ℕ
  packing : Shield.Packing pack np
  ns : ℕ
  separate : Shield.Separation V.N ns
  slope : ℝ
  positive : 1 ≤ slope
  codim : ∀ t, |codim ν t| ≤ slope
  holder : V.H = 8*slope*B
  cost : 0 ≤ V.C
  length : 0 ≤ V.D

theorem rig (hν : IsFreeBoundaryState betaChi ν) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∃ G : Rig ν, G.V.C = K ∧ G.V.D = J := by
  obtain ⟨B,hB⟩ := Source.Lattice.scale_price hν
  let U := B+1
  have hb : 2 ≤ U := by unfold U; linarith only [hB.1]
  have hu : 1 ≤ U := by linarith only [hb]
  have hp := zero_le_one.trans hu
  have he : Source.Lattice.scalePrice ν U := by
    refine ⟨hu,fun t r hr => ?_⟩
    have hl : B ≤ U := (lt_add_one B).le
    exact ⟨(inv_anti₀ (zero_lt_one.trans_le hB.1) hl).trans (hB.2 t r hr).1,
      (hB.2 t r hr).2.trans (mul_le_mul_of_nonneg_right hl (exp_pos _).le)⟩
  obtain ⟨H,hH,hc⟩ := Source.Lattice.codim_bound hν
  obtain ⟨P⟩ := Insertion.pricing hν hp
  obtain ⟨T⟩ := Insertion.rate hν
  obtain ⟨A,hA,ha⟩ := Insertion.edge
  obtain ⟨N,n,hn⟩ := Shield.separation ν
  obtain ⟨C,k,hm⟩ := Gradient.value hν hp
  obtain ⟨D,m,hp'⟩ := Shield.packing ν
  obtain ⟨R,hr⟩ := Variation.graph hν hu
  let V : Schedule ν U :=
    ⟨P,T,K,A,8*(H+1)*U,J,1,N,T.E.α,hp,ha,hA,mul_nonneg (by positivity) hp,hn.pos.le,
      T.E.test.gain,le_rfl⟩
  exact ⟨⟨U,hb,he,V,R,hr,C,k,hm,D,m,hp',n,hn,H+1,le_add_of_nonneg_left hH.le,
    fun t => (hc t).trans (lt_add_one _).le,rfl,hK,hJ⟩,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
