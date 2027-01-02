module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
public import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a fixed degree the required collar always fits into a finite box. Its width depends on the degree and on the physical lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Critical (mem_box_norm)
open StatisticalMechanics (eventually_subset_box)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root (embed)

theorem box_margin {p d : ℕ} (hr : 0 < r) (hd : u+u ≤ r*d) :
    Margin r u (box p) (box (p+d)) := by
  refine ⟨Critical.Cut.box_subset (Nat.le_add_right ..),fun x hx y hy => ?_⟩
  have hx' := mem_box_norm.mp hx
  have hy' := lt_of_not_ge (mt mem_box_norm.mpr hy)
  rw [Nat.cast_add] at hy'
  rw [← smul_sub,← map_sub,norm_smul_of_nonneg hr.le,embed_norm]
  refine hd.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
  have h := norm_sub_norm_le y x
  rw [norm_sub_rev] at h
  linarith

theorem box_covers (hr : 0 < r) {d : ℕ} (hd : u+u ≤ r*d) (m p : ℕ) :
    Covers r u m (box p) (box (p + 2^m * d)) := by
  induction m generalizing p with
  | zero =>
    rw [pow_zero,one_mul]
    exact box_margin hr hd
  | succ m ih =>
    refine ⟨box (p + 2^m*d),ih p,?_⟩
    rw [show p + 2^(m+1)*d = p + 2^m*d + 2^m*d by ring]
    exact ih _

theorem large_enough (hr : 0 < r) (u : ℝ) (m : ℕ) (X : Finset Site) :
    ∃ V, Covers r u m X V := by
  obtain ⟨p,hp⟩ := (eventually_subset_box X).exists
  obtain ⟨d,hd⟩ := exists_nat_gt ((u+u)/r)
  have hu : u+u ≤ r*d := by rw [mul_comm]; exact ((div_lt_iff₀ hr).mp hd).le
  suffices h : ∀ (n : ℕ) (A B : Finset Site), Covers r u n A B → X ⊆ A → Covers r u n X B from
    ⟨_,h m _ _ (box_covers hr hu m p) hp⟩
  intro n
  induction n with
  | zero => exact fun _ _ h ht => (Covers.margin h).shrink ht
  | succ n ih =>
    rintro A B ⟨L,hl,hr'⟩ ht
    exact ⟨L,ih _ _ hl ht,hr'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
