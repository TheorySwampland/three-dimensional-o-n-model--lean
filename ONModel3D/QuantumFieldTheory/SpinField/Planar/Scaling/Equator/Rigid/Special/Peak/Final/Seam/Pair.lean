module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Stress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Record the two physical frames and the uniform scalar and counterterm mismatch needed at the common aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Peak (Sample)
open Peak.Curvature (atStep scale)
variable {r : Rates} {j : ℕ} {q : Sample}

def Fixed (F G : Frame) (u L : ℝ) :=
  DependsOn (F.A-G.A) (box (Count.inner (exp F.t) u) : Set Site) ∧
    prediction (F.A-G.A) (Count.inner (exp F.t) u) ≤ L ∧
    (IsScalarProbe (F.flux u) → IsScalarProbe (G.flux u) →
      IsScalarProbe F.A → IsScalarProbe G.A → 128 ≤ u*exp F.t →
      |F.count u-G.count u| ≤ L)

def Paired (F G : Frame) (d C : ℝ) :=
  F.t = G.t ∧ F.ν = G.ν ∧ ∀ u ∈ Ioc (0:ℝ) 1, |log u| ≤ d/64 →
    Fixed F G u (C*exp (-d))

def price (E : Count.Estimate ν) (H J : ℝ) :=
  max J (counterCost E H 2 J)

theorem fit {V₀ : ℝ → Raw} (E : Count.Estimate F.ν) (he : Edge H) (hh : 0 < H)
    (h₀ : StressData V₀ t d) (hF : F.t = t+1) (hG : G.t = t+1) (hn : F.ν = G.ν)
    (hf : F.V = vector (spacing (t+1)) (V₀ t))
    (hg : G.V = vector (spacing (t+1)) (V₀ (t+1)))
    (hm : ∀ u ∈ Ioc (0:ℝ) 1, |log u| ≤ d/64 →
      DependsOn (F.A-G.A) (box (Count.inner (exp (t+1)) u) : Set Site) ∧
      prediction (F.A-G.A) (Count.inner (exp (t+1)) u) ≤ M*exp (-d)) :
    Paired F G d (price E H M) := by
  refine ⟨hF.trans hG.symm,hn,?_⟩
  intro u hu hl
  obtain ⟨hi,hp⟩ := hm u hu hl
  unfold Fixed
  rw [hF]
  refine ⟨hi,hp.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le),
    fun hX hY hx hy hR => ?_⟩
  have hp' : u^3 * prediction (F.A-G.A) (Count.inner (exp (t+1)) u) ≤ M*exp (-d) :=
    (mul_le_of_le_one_left (prediction_nonneg ..) (pow_le_one₀ hu.1.le hu.2)).trans hp
  have ht := counter (F := F) (G := G) E he hh hu.1 (by rw [hF]; exact hR)
    (hG.trans hF.symm) hn.symm hX hY (U := V₀ t) (V := V₀ (t+1))
    (by rw [hF]; exact hf) (by rw [hF]; exact hg)
    h₀.trace h₀.next_trace h₀.scalar h₀.next_scalar hx hy
    (by rw [hF]; exact hi) (M := M*exp (-d)) (K := 2*exp (-d))
    (by rw [hF]; exact hp') (by rw [hF]; exact h₀.bound u hu.1 hl)
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le))
  exact le_of_eq (by unfold counterCost; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
