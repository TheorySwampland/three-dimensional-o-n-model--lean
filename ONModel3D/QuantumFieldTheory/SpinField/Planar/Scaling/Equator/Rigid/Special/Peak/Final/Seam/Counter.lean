module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Entries
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Bound the absolute counterterm mismatch by the two wall errors, without dividing by a signal. -/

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

def counterCost {ν : Construction.Mesh.Grid.Law} (E : Count.Estimate ν) (H K M : ℝ) :=
  9*(E.B*(Count.volumeCost*(H*33)*(128^3*K+M)))

theorem counter (E : Count.Estimate F.ν) (he : Edge H) (hh : 0 < H)
    (hu : 0 < u) (hm : 128 ≤ u*exp F.t)
    (ht : G.t = F.t) (hn : G.ν = F.ν)
    (hF : IsScalarProbe (F.flux u)) (hG : IsScalarProbe (G.flux u))
    (h : F.V = vector (spacing F.t) U) (k : G.V = vector (spacing F.t) V)
    (hv : ∀ σ, (U σ).trace = 0) (hw : ∀ σ, (V σ).trace = 0)
    (hU : ∀ i j, IsScalarProbe (fun σ => U σ i j))
    (hV : ∀ i j, IsScalarProbe (fun σ => V σ i j))
    (hX : IsScalarProbe F.A) (hY : IsScalarProbe G.A)
    (h₀ : DependsOn (F.A-G.A) (box (Count.inner (exp F.t) u) : Set Site))
    (h₁ : u^3 * prediction (F.A-G.A) (Count.inner (exp F.t) u) ≤ M)
    (h₂ : WallFilter.Linear.Entries (Count.inner (exp F.t) u) (U-V) K) :
    |F.count u - G.count u| ≤ counterCost E H K M := by
  have ha : ∀ i j, IsScalarProbe (fun σ => (U-V) σ i j) :=
    fun i j => (hU i j).sub (hV i j)
  have hk : ∀ σ, ((U-V) σ).trace = 0 := by
    intro σ
    rw [Pi.sub_apply,Matrix.trace_sub,hv,hw,sub_zero]
  have hp := entries hu hm h₂ ha (hX.sub hY) h₀ h₁
  rw [← subtract_count E ht hn hF hG]
  exact ((subtract F G).flux_bound E he hh hu hm hk (vector_difference h k) hp).bound

theorem flux_scalar {T : Equator.Quiet.Profile.Insertion.Rate F.ν}
    {q r : ℝ} (h : F.Transition T u v c a q r) :
    IsScalarProbe (F.flux u) :=
  Count.flux_scalar h.prepared.scalar h.prepared.vector _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
