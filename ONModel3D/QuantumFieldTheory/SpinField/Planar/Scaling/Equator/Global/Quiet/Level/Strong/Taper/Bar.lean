module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Seam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An increasing sequence of openings between two circular arcs.
The direction parameter permits either endpoint to move using the
same estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}

def strip (e a r : ℝ) := {z : ℂ | e*z.re ∈ Ioo (-a) r}

def shown (p e a r : ℝ) := Chord.cap p 12 ∩ (Chord.cap p (-12) ∪ strip e a r)

def slab (p e r v : ℝ) := wall (Chord.cap p) ∩ strip e (-r) v

theorem strip_open (e a r : ℝ) : IsOpen (strip e a r) :=
  isOpen_Ioo.preimage (continuous_const.mul Complex.continuous_re)

theorem shown_open (p e a r : ℝ) : IsOpen (shown p e a r) :=
  (cap_open _ _).inter ((cap_open _ _).union (strip_open _ _ _))

theorem slab_open (p e r v : ℝ) : IsOpen (slab p e r v) :=
  ((cap_open _ _).sdiff isClosed_closure).inter (strip_open _ _ _)

theorem shown_mono (p e a : ℝ) : Monotone (shown p e a) := by
  intro r v hv
  exact inter_subset_inter_right _ (union_subset_union Subset.rfl
    (fun _ hz => ⟨hz.1,hz.2.trans_le hv⟩))

theorem base_le : Chord.cap p (-12) ∩ Chord.cap p 12 ⊆ shown p e a r :=
  fun _ hz => ⟨hz.2,.inl hz.1⟩

theorem shown_zero (p e : ℝ) :
    shown p e 0 0 = Chord.cap p (-12) ∩ Chord.cap p 12 := by
  refine Subset.antisymm ?_ base_le
  rintro z ⟨hz,h|h⟩
  · exact ⟨h,hz⟩
  have hh := h.1.trans h.2
  simp at hh

theorem shown_swap (p a r : ℝ) : shown p (-1) a r = shown p 1 r a := by
  have he : strip (-1) a r = strip 1 r a := by
    ext z
    simp only [strip,mem_ofPred_eq,mem_Ioo,neg_one_mul,one_mul]
    constructor
    · exact fun h => ⟨by linarith only [h.2],by linarith only [h.1]⟩
    exact fun h => ⟨by linarith only [h.2],by linarith only [h.1]⟩
  rw [shown,shown,he]

theorem shown_full (hp : p ∈ Chord.small) : shown p 1 p p = Chord.cap p 12 := by
  refine Subset.antisymm inter_subset_left fun z hz => ⟨hz,?_⟩
  rcases lt_or_ge |z.re| p with h|h
  · exact .inr (show 1*z.re ∈ Ioo (-p) p by rw [one_mul]; exact abs_lt.mp h)
  exact .inl ⟨hz.1,lt_of_lt_of_le hz.2 (far_mono hp left_angle right_angle
    (by norm_num) (h.trans (Complex.abs_re_le_norm _)))⟩

theorem slab_inter : Disjoint (shown p e a r) (slab p e r v) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨_,h|h⟩ ⟨⟨_,hz⟩,hu⟩
  · exact hz (subset_closure h)
  have he : - -r < e*z.re := hu.1
  rw [neg_neg] at he
  exact he.not_ge h.2.le

open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net

theorem slab_cover (m : Seamless 𝓜)
    (hr : Corner.Rotations G ξ) (hp : p ∈ Chord.small) (he : |e| = 1) :
    𝓜 (shown p e a v) ≤ join (𝓜 (shown p e a r)) (𝓜 (slab p e r v)) := by
  have hh : e ≠ 0 := by intro h; simp [h] at he
  have hf : Refined.Cell.Seam 𝓜 {z : ℂ | e*z.re = r} := by
    simpa only [zero_mul,add_zero] using Biarc.line m hr (Or.inl hh : e ≠ 0 ∨ (0:ℝ) ≠ 0) r
  rw [← Strong.Opening.union_net m (shown_open _ _ _ _) (slab_open _ _ _ _)]
  refine (((cap_seam m hr hp (-12)).union hf).unbounded m (shown_open _ _ _ _)).le.trans
    (m.planar.isotone ?_)
  rintro z ⟨⟨hz,hu|hu⟩,hs⟩
  · exact .inl ⟨hz,.inl hu⟩
  by_cases hx : z ∈ closure (Chord.cap p (-12))
  · exact .inl ⟨hz,.inl (interior_subset (by_contra fun h => hs (.inl ⟨hx,h⟩)))⟩
  rcases lt_or_gt_of_ne (show e*z.re ≠ r from fun h => hs (.inr h)) with h|h
  · exact .inl ⟨hz,.inr ⟨hu.1,h⟩⟩
  exact .inr ⟨⟨hz,hx⟩,show e*z.re ∈ Ioo (- -r) v by rw [neg_neg]; exact ⟨h,hu.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
