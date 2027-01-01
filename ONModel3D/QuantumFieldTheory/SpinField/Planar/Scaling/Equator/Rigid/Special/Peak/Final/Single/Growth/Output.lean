module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Compare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The translated cutoff need not agree with the origin of the optical chart in the outer response. The same bound applies to both choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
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
open Pressure (Ratio Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}
open Source.Insertion (drift)
variable {V A₀ σ T : ℝ} {w : Window} {c c' : Point 2}

namespace Panel

variable (p : Panel F w s n m k a q t C J E K D M L H V U A)
include p

theorem outer (hs : 0 < σ)
    (hd : LocalSourceD F w b σ c c' (B-1) V U)
    (hy : 1 ≤ ‖y‖) (hT : 1 ≤ T) (hg : Test T g) :
    |response F w b σ c c' y g| ≤ A*a*T := by
  obtain ⟨hf,hh,hl,he⟩ := hd
  have ht := zero_le_one.trans hT
  exact (p.control.response_bound rfl p.radius hs hy p.scale ht hg
    (p.local_source hf hh) (p.counts _ hl) (p.shift _ hl) (he _ hT _ hg)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.expense.outer
      p.control.station.slice.size.le) ht)

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
