module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Blank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Family
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! The actual magnetic window on a band avoids the entire guard of
the reading. This includes both the convolution radius and the error
from rounding the point to the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical Filter StatisticalMechanics Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Hole)

variable {F : Frame} {q : Hole} {u v : ℝ} {f : Point 2 → ℝ} {D : Finset Site}

def Fits (F : Frame) (q : Hole) (u : ℝ) : Prop :=
  8 * (q.n:ℝ) / exp F.t + (F.ρ + exp (-F.t)) ≤ u

theorem Fits.mono (h : F.Fits q u) (huv : u ≤ v) : F.Fits q v := le_trans h huv

def ringBox (q : Hole) (n : ℕ) := move q.x (box n) \ q.guard

theorem position_sub (F : Frame) (z w : Site) : F.position (z-w) = F.position z - F.position w := by
  rw [sub_eq_add_neg,position_add,position_neg,sub_eq_add_neg]

theorem moved_iff (F : Frame) (z w : Site) (n : ℕ) :
    w ∈ move z (box n) ↔ dist (F.position w) (F.position z) * exp F.t ≤ n := by
  have he : w ∈ move z (box n) ↔ w-z ∈ box n := by
    have h := mem_move (Λ := box n) z (w-z)
    rwa [add_comm z,sub_add_cancel] at h
  rw [he,mem_box_norm,dist_eq_norm,← position_sub,position_norm,div_mul_cancel₀ _ (exp_pos _).ne']

theorem Fits.close (h : F.Fits q u) {z : Site} (hz : z ∈ q.guard) :
    dist (F.position z) (F.position q.x) + (F.ρ + exp (-F.t)) ≤ u := by
  have he := (F.moved_iff q.x z (8*q.n)).mp hz
  push_cast at he
  exact (add_le_add ((le_div_iff₀ (exp_pos _)).mpr he) le_rfl).trans h

theorem Fits.blank_zero (h : F.Fits q u) (hρ : 0 < F.ρ) (hu : 0 < u) :
    ∀ z ∈ q.guard, F.site (F.blank u q.x f) z = 0 :=
  fun _ hz => site_hole hρ hu (h.close hz)

theorem Fits.band_covers (h : F.Fits q u) (hu : 0 < u) (huv : u ≤ v) (f : Point 2 → ℝ) :
    F.CoversField (F.band u v q.x f) (ringBox q ⌈8*v*exp F.t⌉₊) := by
  intro x hx z hz
  have hi : u < dist x (F.position q.x) :=
    lt_of_not_ge fun he => hx (band_zero hu huv (.inl he))
  have ho : dist x (F.position q.x) < 4*v :=
    lt_of_not_ge fun he => hx (band_zero hu huv (.inr he))
  refine Finset.mem_sdiff.mpr ⟨(F.moved_iff ..).mpr ?_,fun hq => hi.not_ge ?_⟩
  · have hm : F.ρ + exp (-F.t) ≤ v :=
      (le_add_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (exp_pos _).le)).trans (h.mono huv)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (Nat.le_ceil _)
    refine (dist_triangle _ x _).trans ?_
    linarith only [ho,hz,hm,hu,huv]
  rw [dist_comm] at hz
  exact (dist_triangle _ (F.position z) _).trans
    ((add_le_add hz le_rfl).trans ((add_comm ..).le.trans (h.close hq)))

theorem ringBox_away (q : Hole) (n : ℕ) : Disjoint (ringBox q n) q.guard :=
  Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2

theorem CoversField.remaining (h : F.CoversField f D) (hd : Disjoint D q.guard) :
    ∀ᶠ n in atTop, F.CoversField f (box n \ q.core) := by
  filter_upwards [eventually_subset_box D] with n hn
  exact h.mono fun _ hx => Finset.mem_sdiff.mpr
    ⟨hn hx,fun hy => Finset.disjoint_left.mp hd hx (q.core_subset hy)⟩

theorem CoversField.field_support (h : F.CoversField f D) (hρ : 0 < F.ρ) (hf : CompactSource f) :
    DependsOn (F.field f) (D : Set Site) := by
  intro σ τ he
  rw [h.field_eq hρ hf.integrable σ,h.field_eq hρ hf.integrable τ]
  exact Finset.sum_congr rfl fun z hz => by rw [he z hz]

theorem Fits.exponential (h : F.Fits q u) (hρ : 0 < F.ρ) (hu : 0 < u)
    (huv : u ≤ v) (hv : 8*v ≤ 1) (hl : 1 ≤ 8*v*exp F.t)
    {B C : ℝ} {N : ℕ} (hc : LocalCost F.ν B C N) (hN : N ≤ ⌈8*v*exp F.t⌉₊)
    (hf : PositiveSource f B) {g : Point 2 → ℝ} (hg : PositiveSource g B) :
    ∀ᶠ n in atTop, Price.Exponential (box n \ q.core) (F.site g)
      (F.field (F.band u v q.x f)) (expense (8*v)) C := by
  have he := h.band_covers hu huv f
  filter_upwards [he.remaining (ringBox_away q _)] with n hn
  exact hc.window rfl hρ ⟨by linarith only [hu,huv],hv⟩ hl hN hg (hf.band F q.x hu huv)
    (he.mono Finset.sdiff_subset) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
