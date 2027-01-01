module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Assembly.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint and exterior applications of the same input panel. The exterior direction may use a cutoff centered at a different point. -/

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


variable {σ : ℝ} {Z : Model ν (B+1) o.initial.g.cost} {r' : Rates} {j : Sample} {A' : ℝ}

theorem active_inner (h : Active o r' γ K R A Z j)
    (ha : 0 ≤ A) (hb : A ≤ A') (hγ : 0 < γ) :
    let M := o.depth j.L j.R j.j
    let F := o.frame r' j.L j.R j.j
    let w := o.window r' j.L j.R j.j
    ∀ t ∈ Icc (0:ℝ) (1+3*γ*M),
    Data F w σ (1+3*γ*M) (exp (γ*M)) B (M/2) (K*exp (K*γ*M)) →
      Bound F w t σ (exp (γ*M)) (A'*o.size j*exp (A'*γ*M)) ∧
      ∀ t' ∈ Icc (0:ℝ) (1+3*γ*M),
        Time F w t t' σ (exp (γ*M)) (A'*o.size j*exp (A'*γ*M)) := by
  intro M F w t ht hd
  obtain ⟨hm,N,p⟩ := h
  have hu := p.control.station.pos
  have hc := increase ha hb hm hγ p.control.station.slice.size
  rw [mul_assoc K γ M] at hd
  exact ⟨(p.bounds (by rw [add_sub_cancel_right]; exact hd) ht).mono hu hc,
    fun t' ht' => (p.times (by rw [add_sub_cancel_right]; exact hd) ht ht').mono hu hc⟩

theorem active_outer (h : Active o r' γ K R A Z j)
    (ha : 0 ≤ A) (hb : A ≤ A') (hγ : 0 < γ) (hs : 0 < σ) :
    let M := o.depth j.L j.R j.j
    let F := o.frame r' j.L j.R j.j
    let w := o.window r' j.L j.R j.j
    ∀ (t : ℝ) (c d : Point 2), LocalSourceD F w t σ c d B (M/2) (K*exp (K*γ*M)) →
      ∀ y, 1 ≤ ‖y‖ → ∀ J ≥ (1:ℝ), ∀ g, Test J g →
        |response F w t σ c d y g| ≤ A'*o.size j*exp (A'*γ*M)*J := by
  intro M F w t c d hd y hy J hJ g hg
  obtain ⟨hm,N,p⟩ := h
  rw [mul_assoc K γ M] at hd
  exact (p.outer hs (c := c) (c' := d) (b := t)
      (by rw [add_sub_cancel_right]; exact hd) hy hJ hg).trans
    (mul_le_mul_of_nonneg_right (increase ha hb hm hγ p.control.station.slice.size)
      (zero_le_one.trans hJ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
