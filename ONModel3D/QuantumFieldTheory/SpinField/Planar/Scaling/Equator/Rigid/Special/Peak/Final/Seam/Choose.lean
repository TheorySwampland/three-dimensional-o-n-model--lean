module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose the comparison and sensor constants once, before selecting the moving interval. -/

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

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

theorem choose (hν : IsFreeBoundaryState betaChi ν) (hK : 0 ≤ K) (hJ : 0 < J) :
    ∃ S : Scheme ν, S.data.C = K ∧ S.data.D = J + shiftPrice S.data.T K loss := by
  obtain ⟨B,hB⟩ := Source.Lattice.scale_price hν
  obtain ⟨H,hH,hc⟩ := Source.Lattice.codim_bound hν
  have hb := zero_le_one.trans hB.1
  obtain ⟨P⟩ := Equator.Quiet.Profile.Insertion.pricing hν hb
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate hν
  obtain ⟨A,hA,he⟩ := Equator.Quiet.Profile.Insertion.edge
  obtain ⟨N,n,hn⟩ := Shield.separation ν
  obtain ⟨C,m₀,hm⟩ := Transport.Gradient.value hν hb
  let data : Schedule ν B :=
    ⟨P,T,K,A,H*B,J+shiftPrice T K loss,1,N,T.E.α,hb,he,hA,mul_nonneg hH.le hb,hn.pos.le,
      T.E.test.gain,le_rfl⟩
  exact ⟨⟨B,data,hB,H,hH,hc,rfl,hK,add_nonneg hJ.le (shiftPrice_nonneg T K loss_pos),
    C,n,hn,m₀,hm⟩,rfl,rfl⟩

def threshold (S : Scheme ν) : ℝ := max (max (S.data.P.size:ℝ) (S.n:ℝ)) (S.m:ℝ)

structure Room (F : Frame) (w : Window) (S : Scheme F.ν) (M c a q : ℝ) : Prop where
  base : Ground F M c S.data.C a q w.v
  count : ∃ J > (0:ℝ), S.data.D = J + shiftPrice S.data.T S.data.C loss ∧
    ∀ v, |v| ≤ M/2 → |F.coefficient 1 v| ≤ J*a*exp (loss*|v|)
  speed : q ≤ loss
  power : q ≤ S.data.σ/2
  fine : threshold S ≤ F.ρ*exp F.t
  smooth : 2*S.data.P.U*F.ρ ≤ w.v
  small : 8*w.v ≤ 1
  ordered : w.u ≤ opening S
  margin : w.v ≤ w.u

theorem Room.prepared {S : Scheme F.ν} (h : Room F w S M c a q) (hs : 0 ≤ s) :
    (rebase F s).Ready S.data.P w.v ∧ 2*S.data.P.U*(rebase F s).ρ ≤ w.v := by
  have hp := h.base
  have hi := exp_pos (-s)
  have hu : 0 ≤ S.data.P.U := by linarith only [S.data.P.spin.size]
  have ht := (mul_le_mul_of_nonneg_left (hp.width hs)
    (mul_nonneg two_pos.le hu)).trans h.smooth
  have hρ : 0 < (rebase F s).ρ := mul_pos hi hp.smooth
  refine ⟨⟨add_nonneg hp.large hs,hρ,?_,?_,h.small⟩,ht⟩
  · rw [resolution]
    exact (le_max_of_le_left (le_max_left ..)).trans h.fine
  rw [mul_assoc] at ht
  linarith only [ht,mul_nonneg hu hρ.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
