module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Translate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the scaled clock alignment to compare the marked local observables. -/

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

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

variable {w' : Window} {a' q' M' l' s' : ℝ} {T : Scheme G.ν}
    {E A J' C' B' r : ℝ} {i : ℕ}

theorem Aperture.transition (h : Aperture F w S a q M l s b d u) :
    F.Transition S.data.T u u S.data.C a q M := by
  have hu := h.prepared.positive.trans_le h.below
  exact h.chain.chain S.data.T u ⟨h.below,by linarith only [h.larger,h.smallWall]⟩
    u ⟨le_rfl,by linarith only [hu]⟩

theorem Signed.mono (h : Signed F u X Y L r) (hl : L ≤ R) (hr : 0 ≤ r) :
    Signed F u X Y R r :=
  ⟨h.base.mono hl,h.bounded,h.gap.mono (mul_le_mul_of_nonneg_right hl hr)⟩

structure Charges (S : Scheme ν) (a u s L : ℝ) : Prop where
  bulk : bulkFee S a u ≤ L
  count : reference S s*u⁻¹*a ≤ L
  spin : spinFee S u ≤ L
  large : 1 ≤ L

theorem marked (h : Aperture F w S a q M l s b d u)
    (h' : Aperture G w' T a' q' M' l' s' b₁ d u)
    (ht : F.t = G.t) (hn : F.ν = G.ν) (hf : 640 ≤ u*exp F.t)
    (hi : Fixed F G u r) (hr : 0 ≤ r) (he : Charges S a u s L) :
    Signed F u (mark F u) (mark G u) (L+L*L) r ∧ Local F u F.bare L := by
  have hu : 8*u ≤ 1 := by linarith only [h.larger,h.smallWall]
  have ha := h.transition
  have hb := h'.transition
  have hx := (h.local_bulk h.below hu).mono he.bulk
  have hy := hb.prepared.scalar.bounded
  have hc := hi.2.2 (flux_scalar ha) (flux_scalar hb)
    ha.prepared.scalar hb.prepared.scalar (by linarith only [hf])
  have hk := le_mul_of_one_le_left hr he.large
  have hp : Signed F u F.A G.A L r :=
    ⟨hx,hy,⟨hx.1.sub hy,hi.1,hi.2.1.trans hk⟩⟩
  have hs := (h.local_spin h.below hu).mono he.spin
  have hj := h.reference_at h.below (by linarith only [hu])
  rw [abs_div,abs_of_pos h.chain.size,div_le_iff₀ h.chain.size] at hj
  exact ⟨mark_signed ht hn hp hs (hj.trans he.count) (hc.trans hk),hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
