module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Band.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Prepare the sampling constants once, uniformly over the central chart times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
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
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}
open Single (Station reach fixed singleCost Regular)
variable {s : Schedule F.ν B} {n m k : ℕ} {Z E : ℝ} {v₀ : Point 2 → ℝ}
open Source.Strong (Placement)
open Source.Cloud (leg)
open StatisticalMechanics
variable {τ : ℝ}
variable {n₀ n₁ : ℕ} {X₁ : ℝ}
open Delay.Central (Floor Well)
variable {o : Scene hν hS hp} {R₀ : ℝ}
open Single (Model)
open Peak (Sample)
variable {r₀ : Rates}

def setup (s : Schedule ν (budget B)) (D : ℝ) : Schedule ν (budget B) :=
  {s with H := 2+|B*B^2|, holder := by positivity, D := D*exp 1}

theorem visit {W : Model F.ν (budget B) L} (h : W.Mesh F w.v w.u)
    (hd : 0 < D)
    (hf : Source.Cloud.Slice F L a q τ w.v)
    (hq : 0 ≤ q) (hx : q ≤ W.base.σ/2) (he : w.v^(-q) ≤ exp M)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, |F.coefficient 1 t| ≤ D*a*exp (1*|t|))
    (ht : t ∈ Icc (0:ℝ) 1) :
    Station F (setup W.base D) W.n W.m W.k a q τ w.v w.u W.C W.J (exp M) ∧
      |F.correction 1 0 (fun _ => t)/a| ≤ (setup W.base D).D := by
  have hp := h.station 0 M hf hq hx he
  refine ⟨⟨⟨hp.mesh.base,hp.mesh.size,hp.mesh.price,hp.mesh.sensor,hp.mesh.cut,
    hp.mesh.fine,hp.mesh.threshold,hp.mesh.cubic⟩,hp.sensor,hp.packing,hp.separation,
    hp.threshold,hp.slice,hp.sign,hp.slow,hp.holder,hp.small,hp.room,hp.factor⟩,?_⟩
  rw [abs_div,abs_of_pos hf.size,div_le_iff₀ hf.size]
  have ha := hf.size
  exact (hc t ht).trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by rw [one_mul,abs_of_nonneg ht.1]; exact ht.2 : 1*|t| ≤ 1)) (mul_nonneg hd.le ha.le))
      |>.trans_eq (show D*a*exp 1 = D*exp 1*a by ring))

def Screen (o : Scene hν hS hp) (r : Rates) (b C R₀ : ℝ) :=
  o.Late fun z => Cover (o.frame r z.L z.R z.j) (o.window r z.L z.R z.j) b C R₀

def Result (o : Scene hν hS hp) (r : Rates) (γ : ℝ) :=
  ∃ U ≥ (1:ℝ), o.Late fun z =>
    let M := o.depth z.L z.R z.j
    let F := o.frame r z.L z.R z.j
    let w := o.window r z.L z.R z.j
    ∀ t ∈ Icc (0:ℝ) 1, Seam.Priced (U*o.size z) (2*(γ*M)) (Seam.P F w t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
