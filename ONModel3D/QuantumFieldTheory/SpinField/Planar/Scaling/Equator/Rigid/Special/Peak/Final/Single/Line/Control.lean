module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Line.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common interpolation bound handles the mean, the sensor and their product. The large rough price only enters the interpolation order. -/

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
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Pressure (Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}

def rough (C ρ : ℝ) := 1 + Points.price C ρ 2 + (Points.price C ρ 4 + Points.price C ρ 4)

def roughRead (s : Schedule ν B) (K D u N : ℝ) :=
  2*s.P.A*guardPrice s u*(N+K) + D*((B+1)*(2*(N+K)))

structure Control (F : Frame) {B : ℝ} (s : Schedule F.ν B) (n m k : ℕ)
    (a q t l u C J E K D M L H : ℝ) : Prop where
  station : Station F s n m k a q t l u C J E
  ratio : Pressure.Ratio F B K
  positive : 0 ≤ K
  transfer : Transfer 1 M L
  step : 0 ≤ L
  unit : 1 ≤ H
  cost : 2*(rough C F.ρ+K) ≤ M
  series : roughRead s K D u (rough C F.ρ) ≤ M
  sensor : 8*Wall.pointFee s.P C ≤ H
  pair : Points.pairCost s.P C s.N ≤ H
  left : singleCost s ≤ H
  joint : fee s C J E D ≤ H
  expense : L*(4*(2*(1+K))+1)+4*(2*(1+K)) ≤ H


namespace Control

variable (h : Control F s n m k a q t l u C J E K D M L H)
include h

theorem power : 1 ≤ rough C F.ρ := by
  have ht (n : ℕ) := Points.price_nonneg h.station.sensor.positive.le
    h.station.ready.smooth n
  exact (le_add_of_nonneg_right (ht 2)).trans (le_add_of_nonneg_right (add_nonneg (ht 4) (ht 4)))

theorem power_two (x : Point 2) : Power F B (cell F x) (F.point x) 2 (rough C F.ρ) := by
  have hr := Points.price_nonneg h.station.sensor.positive.le h.station.ready.smooth 4
  exact (h.station.sensor.power x 2).mono ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (add_nonneg hr hr)))

theorem power_pair (x : Point 2) :
    Power F B (cell F 0 ∪ cell F x) (F.point 0*F.point x) 2 (rough C F.ρ) := by
  have hr := Points.price_nonneg h.station.sensor.positive.le h.station.ready.smooth 2
  exact ((h.station.sensor.power 0 4).product (h.station.sensor.power x 4)).mono
    (le_add_of_nonneg_left (add_nonneg zero_le_one hr))

theorem point (hf : PositiveSource f B) (x : Point 2) :
    |F.mean f (F.point x)| ≤ H := (h.station.sensor.mean hf x).trans h.sensor

theorem marked_bound {Ω : Finset Site} (hf : Base s f) (hg : Increment g)
    (hx : Power F B I X 2 (rough C F.ρ))
    (hy : Power F B Ω (F.point 0 * X) 2 (rough C F.ρ))
    (hθ : θ ∈ Icc (0:ℝ) 1)
    (hd : ∀ b, Guard F u a (guardPrice s u) b → θ ≠ 1 → Disjoint I b.guard)
    (hc : |F.correction u 0 ω| ≤ D*a) :
    Series (a*M) (marked F u f g ω θ X) := by
  obtain ⟨b,hb⟩ := h.station.guard
  refine (marked_series (P := s.P) h.station.ready.smooth h.ratio hf.positive hg.small
    hx hy hb h.station.pos (zero_le_one.trans h.power) h.positive hθ (hd _ hb) hc).mono ?_
  exact le_trans (le_of_eq (by unfold markedCost roughRead; ring))
    (mul_le_mul_of_nonneg_left h.series h.station.slice.size.le)

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
