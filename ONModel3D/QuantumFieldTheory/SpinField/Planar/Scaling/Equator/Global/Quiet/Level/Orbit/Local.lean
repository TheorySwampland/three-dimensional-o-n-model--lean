module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Notch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Route
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The first comparison sees a finite disk in its forward
corridor. The ambient upper region may reach the other pole, so
we exhaust its algebra after applying the uniform local estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Loop.Time
open Pivot (swing swing_open Track corridor corridor_open corridor_rim corridor_track
  corridor_room corridor_pivot sector near_im fare)
open Strong.Hinge (Paid)
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {l s : ℝ} {L R U Y : Set ℂ}

def core (l : ℝ) := ball (0:ℂ) (radius l)

def cover (l : ℝ) (R : Set ℂ) (n : ℕ) := (R ∩ bridge l) ∩ ball (0:ℂ) (2+n)

theorem cover_open (l : ℝ) (ho : IsOpen R) (n : ℕ) : IsOpen (cover l R n) :=
  (ho.inter (bridge_open l)).inter isOpen_ball

theorem cover_mono (l : ℝ) (R : Set ℂ) : Monotone (cover l R) :=
  fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (add_le_add le_rfl (Nat.cast_le.mpr h)))

theorem cover_all (l : ℝ) (R : Set ℂ) : ⋃ n, cover l R n = R ∩ bridge l := by
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
  intro z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  exact mem_iUnion.mpr ⟨n,hz,mem_ball_zero_iff.mpr (by linarith only [hn])⟩

theorem Scale.core_subset (p : Scale l s) (n : ℕ) : R ∩ core l ⊆ cover l R n := by
  intro z hz
  exact ⟨⟨hz.1,bridge_disk l hz.2⟩,ball_subset_ball
    (show radius l ≤ 2+(n:ℝ) by linarith only [p.radius_size.2,show 0 ≤ (n:ℝ) from Nat.cast_nonneg n]) hz.2⟩

theorem Scale.pivot_strip (p : Scale l s) :
    Pivot.Strip bottom (corridor (radius l) (chip l)) (radius l) turn (chip l) (gap s) := by
  have hi : chip l ∈ Ioc 0 (radius l) :=
    ⟨p.chip_pos,by linarith only [p.chip_pos,p.fits]⟩
  exact ⟨bottom_shallow _,bottom_open,corridor_open _ _,p.radius_size,turn_short,bottom_thin _,
    roof_thin _,fun _ => corridor_room p.chip_pos,
    (ball_subset_ball (by linarith only [p.gap_small,gap_pos s])).trans (corridor_pivot hi),
    gap_pos _,by linarith only [p.gap_small,gap_pos s],hi.2⟩

namespace Slot

variable (p : Slot l s Y)
include p

theorem track (hr : R ⊆ bottom) (hy : bottom \ closure Y ⊆ R) (n : ℕ) :
    Track bottom (corridor (radius l) (chip l)) (R ∩ core l) (cover l R n)
      Y (radius l) turn (angle l s) := by
  have hl := p.size.length.1
  refine corridor_track (bottom_shallow _) bottom_open
    (p.band (by unfold radius; linarith only [hl])) (bottom_thin _) p.size.chip_pos
    turn_short (by norm_num [turn]) p.size.angle_pos p.size.angle_small ?_ ?_ ?_
  · exact fun _ h => ⟨h.1.1.1,bridge_forward p.size h.1.1.2 h.2⟩
  · exact fun _ h => ⟨hr h.1.1.1,bridge_forward p.size h.1.1.2 h.2⟩
  exact fun _ h => p.size.core_subset n ⟨hy ⟨h.1.1.1,h.2⟩,h.1.1.2⟩

theorem tip (hr : R ⊆ bottom) (hy : bottom \ closure Y ⊆ R) (n : ℕ) :
    cover l R n ∩ ball 0 (2*chip l) =
      Strong.Hinge.arc (Pivot.axis 0) 0 ∩ ball 0 (2*chip l) := by
  rw [← bottom_arc]
  refine Subset.antisymm (fun _ h => ⟨hr h.1.1.1,h.2⟩) ?_
  intro z hz
  have hn := p.near.closure_left isOpen_ball
  have hi : 2*chip l ≤ radius l := by linarith only [p.size.chip_pos,p.size.fits]
  exact ⟨p.size.core_subset n ⟨hy ⟨hz.1,fun h => disjoint_left.mp hn h hz.2⟩,
    ball_subset_ball hi hz.2⟩,hz.2⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {T b C : ℝ}

local notation "𝓜" => planeNet G.net

theorem local_price (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (hr : Corner.Rotations G ξ)
    (hc : ∀ M, IsOpen M → Set.Nonempty M → Cyclic (𝓜 M) G.vacuum)
    (hC : 0 ≤ C) (hu : Pivot.Uniform (ξ T) 𝓜 C)
    (ho : IsOpen R) (ho' : IsOpen Y) (hd : Disjoint R Y)
    (hR : R ⊆ bottom) (hy : bottom \ closure Y ⊆ R)
    (hp : Paid (ξ T) 𝓜 (ratio*l) (thickness (16*s)) 0 b) :
    chargeAt (ξ T) (𝓜 (R ∩ core l)) (𝓜 (R ∩ bridge l)) (𝓜 Y) ≤
      fare turn (gap s) (angle l s) b C := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hD : Seam 𝓜 (frontier bottom) := by
    rw [bottom_arc]
    exact (Pivot.axis 0).score_rim m hr 0 0
  have hs : Seam 𝓜 (frontier (sector bottom (radius l) turn)) := by
    refine rim_inter m ?_ (Refined.Cell.disk m _ p.size.radius_size.1)
    rw [bottom_arc,Pivot.swing_arc]
    exact (Pivot.axis turn).score_rim m hr 0 0
  refine Pivot.open_charge m v.unit (cover_mono l R) (cover_open l ho)
    (cover_all l R) (inter_subset_inter_right _ (bridge_disk l))
    (m.planar.locality (hd.mono_left inter_subset_left)) ?_
  intro n
  refine Turn.track (p.track hR hy n) p.size.pivot_strip (route p.size.radius_size.1 _)
    q v hr hc (ho.inter isOpen_ball) (cover_open l ho n) ho' (corridor_open _ _)
    (isBounded_ball.subset inter_subset_right) (p.size.core_subset n)
    (hd.mono_left (inter_subset_left.trans inter_subset_left))
    (corridor_rim m hr p.size.radius_size.1 _) hs hD hC hu (a := 0) (by norm_num)
    (gap_pos _) p.size.gap_small (p.tip hR hy n) p.near ?_
  rw [neg_zero,show chip l/2 = ratio*l by unfold chip; ring,
    show 4*gap s = thickness (16*s) by unfold gap; ring]
  exact hp

end Slot
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
