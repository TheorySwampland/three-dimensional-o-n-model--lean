module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the exact smooth cell mass at the common clock to compare two loadings. -/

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

open Equator.Quiet.Profile.Insertion (Edge cut_mem cut_zero cut_one)
variable {δ ρ τ σ D₀ : ℝ} {w' : Window}

structure Cells (F G : Frame) (K ρ : ℝ) : Prop where
  law : IsFreeBoundaryState betaChi F.ν
  clock : F.t = G.t
  equal : G.ν = F.ν
  start : 0 ≤ F.t
  left : 0 < F.ρ
  right : 0 < G.ρ
  first : F.ρ + exp (-F.t) ≤ ρ
  second : G.ρ + exp (-G.t) ≤ ρ
  small : ρ ≤ 1
  scale : F.cellUnit * Report.unit F.ν ⌈exp F.t⌉₊ ≤ K

structure Load (f g : Point 2 → ℝ) (H R ρ ε : ℝ) : Prop where
  first : PositiveSource f H
  second : PositiveSource g H
  left : ∀ x, ‖x‖ > R → f x = 0
  right : ∀ x, ‖x‖ > R → g x = 0
  diff : ∀ x y, dist x y ≤ ρ → |g x-f y| ≤ ε

namespace Cells
variable (h : Cells F G K ρ)
include h

theorem error (hf : Load f g H R (2*ρ) ε) (z : Site) :
    |G.site g z-F.site f z| ≤ (3*ε)*F.cellUnit := by
  have ht : G.position z = F.position z := by
    funext n
    change Count.dilation (exp G.t) n z = Count.dilation (exp F.t) n z
    rw [h.clock]
  have hs : G.cellUnit = F.cellUnit := by simp only [Frame.cellUnit,h.clock,h.equal]
  have he : 0 ≤ ρ := (add_pos h.left (exp_pos _)).le.trans h.first
  have hg := Frame.site_error (z := z) (v := f (F.position z)) h.right hf.second.integrable
    (fun x hx => hf.diff x _ (by rw [dist_comm,← ht]
                                 exact hx.trans (h.second.trans (by linarith only [he]))))
  have hi := Frame.site_error (z := z) (v := g (F.position z)) h.left hf.first.integrable
    (fun x hx => (abs_sub_comm ..).trans_le (hf.diff _ x
      (hx.trans (h.first.trans (by linarith only [he])))))
  rw [hs] at hg
  have ha := hf.diff (F.position z) (F.position z) (by rw [dist_self]; positivity)
  have hh : |g (F.position z)*F.cellUnit - f (F.position z)*F.cellUnit| ≤ ε*F.cellUnit := by
    rw [← sub_mul,abs_mul,abs_of_pos F.cellUnit_pos]
    exact mul_le_mul_of_nonneg_right ha F.cellUnit_pos.le
  rw [abs_le] at hi hg hh ⊢
  constructor <;> linarith only [hi,hg,hh]

end Cells

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
