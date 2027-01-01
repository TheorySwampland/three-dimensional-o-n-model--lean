module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Allow a signed local difference at the origin in addition to the field change. -/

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

open Source.Insertion (mean_sub)

structure Signed (F : Frame) (u : ℝ) (X Y : Observable) (L r : ℝ) : Prop where
  base : Local F u X L
  bounded : IsBoundedObservable Y
  gap : Local F u (X-Y) (L*r)

theorem masked (hρ : 0 < F.ρ) (hf : PositiveSource f H)
    (hx : IsBoundedObservable X) (u : ℝ) (z : Site) : IsBoundedObservable (F.mask u z f X) := by
  have hh := hf.removed F u z
  exact hx.mul (Frame.covered_weight hρ ⟨hh.integrable.neg,hh.compact.neg⟩)

namespace Contact

variable (h : Contact F G f g i B C H K r u)
include h

theorem delta (hx : Signed F u X Y L r) :
    |F.mean f (F.mask u 0 f X) - G.mean g (G.mask u 0 g Y)| ≤ K*L*(8*C+1)*r := by
  have hh := (h.central hx.gap).right
  rw [Frame.mask_sub,mean_sub (Frame.covered_weight h.right h.second.toCompactSource)
    (masked h.right h.second hx.base.1 ..) (masked h.right h.second hx.bounded ..)] at hh
  exact (abs_sub_le _ (G.mean g (G.mask u 0 g X)) _).trans
    ((add_le_add (h.central hx.base).gap hh).trans_eq (by ring))

theorem mixed {V : Observable} (hx : Signed F u X Y L r) (hv : Local F u V R)
    (hd : 10*(u+u) ≤ dist (F.position 0) (F.position z)) :
    |linked F u f X z V - linked G u g Y z V| ≤
      2*(K*L*(K*R))*(16*C+1)*r := by
  have hh := (h.connected hx.gap hv hd).right
  unfold linked at hh
  rw [Frame.mask_sub,Source.Cloud.cov_sub (Frame.covered_weight h.right h.second.toCompactSource)
    (masked h.right h.second hx.base.1 ..) (masked h.right h.second hx.bounded ..)
    (masked h.right h.second (X := shift z V) (hv.1.translate z) u z)] at hh
  exact (abs_sub_le _ (linked G u g X z V) _).trans
    ((add_le_add (h.connected hx.base hv hd).gap hh).trans_eq (by ring))

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
