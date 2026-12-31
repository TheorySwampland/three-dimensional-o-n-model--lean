module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All modifications to the floor at the outer scale remain
within a quadratic strip. Thus four short reverse readings and
one outer reading suffice at every sufficiently small scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Metric Set Biarc Loop.Time
open Refined.Cell (Seam)
open Strong.Hinge (arc Paid)
open Strong.Opening (frameCharge)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal RealInnerProductSpace

namespace Tent

variable {f : Frame} {α β x L t : ℝ} {z : ℂ} {y : Space} {Y : Set Space}

namespace Data

variable (h : Data f α β x L)
include h

theorem central (hz : z ∈ ball 0 outer) (hy : stereo z ∈ (patch f α β x L).below)
    (hn : z ∉ arc f β) : ‖stereo z-f.base‖ ≤ 10^9*L := by
  have hh := Strong.Chord.contract z 0
  rw [sub_zero,← axis_base 0] at hh
  have hu : ‖stereo z-f.base‖ ≤ 1/100 := by
    have hi : ‖stereo z-north‖ < outer := hh.trans_lt (mem_ball_zero_iff.mp hz)
    unfold outer at hi
    exact (norm_sub_le_norm_sub_add_norm_sub _ north _).trans
      (by rw [norm_sub_rev north]; linarith only [hi,h.pole])
  have ht : |⟪f.tangent,stereo z⟫| ≤ 2*10^8*L := by
    have ho : ¬ (⟪f.tangent,stereo z⟫ ≤ x-10*L ∨ x-L/10^5 ≤ ⟪f.tangent,stereo z⟫) :=
      fun ho => hn ((h.off (stereo_unit z) ho).1.mp hy)
    push Not at ho
    exact abs_le.mpr (by constructor <;>
      linarith only [ho.1,ho.2,(abs_le.mp h.start).1,(abs_le.mp h.start).2,h.length.1])
  have h₁ : f.score β (stereo z) ≤ 0 := le_of_not_gt hn
  have h₂ : 0 < f.score α (stereo z) := (hy.resolve_left hn).1
  rw [f.score_chord β (stereo_unit z)] at h₁
  rw [f.score_chord α (stereo_unit z)] at h₂
  have hn' : |⟪f.normal,stereo z⟫| ≤ 6*‖stereo z-f.base‖^2 := by
    exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,
      mul_le_mul_of_nonneg_right (abs_le.mp h.roof).2 (sq_nonneg ‖stereo z-f.base‖),
      mul_le_mul_of_nonneg_right (abs_le.mp h.floor).1 (sq_nonneg ‖stereo z-f.base‖),
      (sq_nonneg ‖stereo z-f.base‖)])
  linarith only [ht,hn',tangent_chord f (stereo_unit z) (hu.trans (by norm_num)),
    mul_le_mul_of_nonneg_right hu (norm_nonneg (stereo z-f.base)),h.length.1]

theorem display (hv : View f α β x L Y) (ht : 10^16*L ≤ t)
    (hz : z ∈ ((stereo ⁻¹' (patch f α β x L).below) ∩ ball 0 outer) ∪ (stereo ⁻¹' Y))
    (hn : z ∉ arc f β) : z ∈ f.disk (t/1000000) ∧ -width L ≤ f.score β (stereo z) := by
  have hh (hi : ‖stereo z-f.base‖ ≤ 10^9*L) : z ∈ f.disk (t/1000000) :=
    show ‖stereo z-f.base‖ < t/1000000 by linarith only [hi,h.length.1,ht]
  rcases hz with hz|hz
  · have hi := h.central hz.2 hz.1 hn
    have h₂ : 0 < f.score α (stereo z) := (hz.1.resolve_left hn).1
    refine ⟨hh hi,?_⟩
    rw [f.score_chord α (stereo_unit z)] at h₂
    rw [f.score_chord β (stereo_unit z),width]
    linarith only [h₂,pow_le_pow_left₀ (norm_nonneg _) hi 2,
      mul_le_mul_of_nonneg_right (abs_le.mp h.roof).2 (sq_nonneg ‖stereo z-f.base‖),
      mul_le_mul_of_nonneg_right (abs_le.mp h.floor).1 (sq_nonneg ‖stereo z-f.base‖),sq_nonneg L]
  exact ⟨hh (h.near (show z ∈ window f x L from (hv.near _ hz).trans_lt
    (by linarith only [h.length.1]))),(abs_le.mp (hv.floor _ hz)).1⟩

theorem small_tip : 10000000*tip L ≤ chip L := by
  have hh : chip L ≤ 1/10^6 := by unfold chip; linarith only [h.length.2]
  have hp : 0 ≤ chip L := div_nonneg h.length.1.le (by norm_num)
  unfold tip
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hh 2) hp,hp]

end Data

def cost (L C u v w : ℝ) :=
  (fare angle (tip L) (turn L) u C + fare angle (tip L) (turn L) v C) +
    ENNReal.ofReal w + (fare angle (tip L) (turn L) u C + fare angle (tip L) (turn L) v C)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C u v w : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

theorem Data.price (h : Data f α β x L)
    (q : Lower.Source G τ V) (vx : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ) (hc : Corner.Circles G)
    (hC : 0 ≤ C) (hU : Uniform (ξ T) 𝓜 C)
    (hy : IsOpen Y) (hn : (stereo ⁻¹' Y).Nonempty)
    (hs : Seam 𝓜 (frontier (stereo ⁻¹' Y)))
    (hv : View f α β x L Y)
    (hd : Disjoint (stereo ⁻¹' (patch f α β x L).below) (stereo ⁻¹' Y))
    (ht : t ∈ Icc (10^16*L) arm)
    (h₁ : Paid (ξ T) 𝓜 (chip L/2) (4*tip L) (-α) u)
    (h₂ : Paid (ξ T) 𝓜 (chip L/2) (4*tip L) (-β) v)
    (h₃ : Paid (ξ T) 𝓜 (chip L/2) (4*tip L) α u)
    (h₄ : Paid (ξ T) 𝓜 (chip L/2) (4*tip L) β v)
    (hw : Paid (ξ T) 𝓜 t (width L) β w) :
    frameCharge (ξ T) 𝓜 (stereo ⁻¹' (patch f α β x L).below) (window f x L)
      (stereo ⁻¹' Y) ≤ cost L C u v w := by
  obtain ⟨k,j,hk,hj⟩ := h.choose
  have ha := (component (f.base-north) 0).trans h.pole
  change |f.base 0-1| ≤ 1/10^40 at ha
  have hp := h.length.1
  have hi : f.disk t ⊆ ball 0 outer :=
    fun z hz => h.large (lt_of_lt_of_le (show ‖stereo z-f.base‖ < t from hz) ht.2)
  exact (h.pair hk hj hv hd).price q vx hr hl hc hC hU hy hn (window_open _ _ _)
    (window_rim ⟨q.planar,q.circles⟩ hr _ _ _) hs (by norm_num [angle])
    (by unfold turn angle; linarith only [h.length.2])
    (by unfold tip chip; positivity) h.small_tip h₁ h₂ h₃ h₄ (o := f) rfl
    (by linarith only [(abs_le.mp ha).1]) hi (fun _ hz => h.display hv ht.1 hz) hw

end Tent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
