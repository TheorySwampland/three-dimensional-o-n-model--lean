module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Assemble the two physical outputs from a local test, an aperture comparison and a common pressure bound. -/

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

theorem agreement (h : Aperture F w S a q M l s b d u)
    (h' : Aperture G w' T a' q' M' l' s' b₁ d u)
    (hσ : 0 < σ) (ht : S.data.N = T.data.N) (ha : S.slope*S.B ≤ A)
    (hb : Budget S a b d σ s u B E) (hb' : Budget T a' b₁ d σ s' u B E)
    (he : Charges S a u s L) (hi : Fixed F G u r)
    (hc : Contact F G (Single.field F w 0 σ 0) (Single.field G w' 0 σ 0)
      i B' C J K r u) :
    Agreement F G w w' σ d u B E A S.data.N K C r (L+L*L) L := by
  obtain ⟨hm,hn⟩ := marked h h' hc.time hc.equal.symm hc.fine hi hc.close.radius.1.le he
  exact ⟨hσ,⟨S,a,q,M,l,s,b,h,hb,rfl,ha⟩,⟨T,a',q',M',l',s',b₁,h',hb',ht.symm⟩,
    ⟨i,B',J,hc⟩,hm,hn⟩

theorem restore {D : ℝ}
    (h : Agreement (rebase F (v+1)) (rebase G v) (resize w (v+1)) (resize w' v)
      σ d u B E A H K C r L R)
    (hp : pGap K L C r E ≤ D) (hk : A*sensorGap H K L R C r E B ≤ D) :
    |P F w (v+1) σ - P G w' v σ| ≤ D ∧
    ∀ x : Point 2, 10^8*d ≤ ‖x‖ → ‖x‖ ≤ exp (-(v+1))*w.f → ‖x‖ ≤ exp (-v)*w'.f →
      |k F w (v+1) σ x - k G w' v σ x| ≤ D := by
  constructor
  · simpa only [P_rebase,zero_add] using h.base.trans hp
  intro x hx hf hg
  simpa only [k_rebase,zero_add] using (h.kernel hx hf hg).trans hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
