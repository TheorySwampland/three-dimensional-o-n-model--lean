module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Combine the stress and its contact spin into a single signed test before comparison. -/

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

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

variable {p y₀ : Hole} {E A : ℝ}

def mark (F : Frame) (u : ℝ) := F.A - (F.count u - (3-codim F.ν F.t)) • F.bare

theorem Local.remove (hx : Local F u X L) (hy : Local F u Y R) (hc : |c| ≤ M) :
    Local F u (X-c • Y) (L+M*R) := by
  refine ⟨hx.1.sub (hy.1.smul _),?_,?_⟩
  · intro ξ ζ h
    simp only [Pi.sub_apply,Pi.smul_apply,hx.2.1 h,hy.2.1 h]
  rw [sub_eq_add_neg,← neg_smul]
  refine (prediction_add_le hx.1 (hy.1.smul _) _).trans (add_le_add hx.2.2 ?_)
  rw [prediction_smul,abs_neg]
  exact mul_le_mul hc hy.2.2 (prediction_nonneg ..) ((abs_nonneg _).trans hc)

theorem mark_signed (ht : F.t = G.t) (hn : F.ν = G.ν)
    (hx : Signed F u F.A G.A L r) (hy : Local F u F.bare R)
    (he : |F.count u-(3-codim F.ν F.t)| ≤ M) (hd : |F.count u-G.count u| ≤ M*r) :
    Signed F u (mark F u) (mark G u) (L+M*R) r := by
  refine ⟨hx.base.remove hy he,hx.bounded.sub (G.bare_bounded.smul _),?_⟩
  have hi : mark F u-mark G u = F.A-G.A-(F.count u-G.count u) • F.bare := by
    have hb : F.bare = G.bare := by rw [Frame.bare,Frame.bare,ht,hn]
    rw [mark,mark,hb,ht,hn,sub_sub_sub_comm,← sub_smul,sub_sub_sub_cancel_right]
  rw [hi]
  exact (hx.gap.remove hy hd).mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
