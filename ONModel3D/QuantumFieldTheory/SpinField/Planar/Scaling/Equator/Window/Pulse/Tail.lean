module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Profile
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Return from all finite-arm profiles to a whole late-time tail.
A sequence violating the lower bound at v automatically bounds the
arm at v. This is the only upper bound needed for compactness. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open Filter Set
open scoped Topology

/-- Lower limit formulation allowing divergence to positive infinity. -/
def TailLower (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ b < a, ∀ᶠ s in atTop, b ≤ f s

theorem TailLower.ereal {f : ℝ → ℝ} {a : ℝ} (h : TailLower f a) :
    (a : EReal) ≤ liminf (fun s => (f s : EReal)) atTop := by
  refine (le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr fun x hx => ?_
  obtain ⟨b, hxb, hba⟩ := EReal.exists_between_coe_real hx
  exact (h b (EReal.coe_lt_coe_iff.mp hba)).mono fun _ hs =>
    hxb.le.trans (EReal.coe_le_coe_iff.mpr hs)

theorem TailLower.real {f : ℝ → ℝ} {a : ℝ} (h : TailLower f a)
    (hc : IsCoboundedUnder (· ≥ ·) atTop f) :
    IsBoundedUnder (· ≥ ·) atTop f ∧ a ≤ liminf f atTop := by
  have hb := isBoundedUnder_of_eventually_ge (h _ (sub_lt_self a zero_lt_one))
  exact ⟨hb, (le_liminf_iff' hc hb).mpr h⟩

/-- Actual finite-arm secant F and strip rate X. The two-word estimates
are needed only on common limiting profiles with finite positive-length
readings. All time thresholds before extraction are allowed to vary. -/
structure Lattice (F : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (B C H E : ℝ) : Prop where
  strip : ∀ᶠ s in atTop, X s ∈ Icc 0 B
  order : ∀ᶠ s in atTop, OrderedArm (fun v => F v s)
  words : ∀ (t : ℕ → ℝ) (q : ℝ → ℝ) (z : ℝ), Tendsto t atTop atTop →
    Tendsto (X ∘ t) atTop (𝓝 z) →
    TendstoLocallyUniformlyOn (fun n v => F v (t n)) q atTop (Ioi 0) →
    Words q z C H E

variable {F : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {B C H E : ℝ}

/-- The same positive constant works for every fixed relative length.
Only the late threshold depends on the length and the tolerance. -/
theorem Lattice.lower (h : Lattice F X B C H E)
    (hC : 0 ≤ C) (hH : 0 < H) (hE : 0 < E) :
    ∃ A : ℝ, 0 < A ∧ ∀ v : ℝ, 0 < v →
      TailLower (fun s => F v s - X s) (-(A * v ^ exponent)) := by
  obtain ⟨_, hx⟩ := h.strip.exists
  obtain ⟨A, hA, hu⟩ := profile_bound (hx.1.trans hx.2) hC hH hE
  refine ⟨A, hA, fun v hv b hb => ?_⟩
  by_contra hn
  have hbad : ∃ᶠ s in atTop, F v s - X s < b :=
    (not_eventually.mp hn).mono fun _ h' => lt_of_not_ge h'
  have hw := hbad.and_eventually (h.strip.and h.order)
  choose s hs hlow hX hf using fun n : ℕ => frequently_atTop.mp hw (n : ℝ)
  have hs' := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  obtain ⟨z, hz, i, hi, hl⟩ := isCompact_Icc.tendsto_subseq (x := X ∘ s) hX
  have hcap (n : ℕ) : F v (s (i n)) ≤ B := by
    have hb₀ : b < 0 := hb.trans_le (neg_nonpos.mpr
      (mul_nonneg hA.le (Real.rpow_nonneg hv.le _)))
    linarith only [hb₀, hlow (i n), (hX (i n)).2]
  obtain ⟨j, q, hj, hq⟩ := OrderedArm.extract (f := fun n u => F u (s (i n)))
    (fun n => hf (i n)) hv hcap
  let t := s ∘ i ∘ j
  have ht : Tendsto t atTop atTop := hs'.comp (hi.tendsto_atTop.comp hj.tendsto_atTop)
  have htX : Tendsto (X ∘ t) atTop (𝓝 z) := hl.comp hj.tendsto_atTop
  have hq' (u : ℝ) (hu : 0 < u) : Tendsto (F u ∘ t) atTop (𝓝 (q u)) :=
    hq.tendsto_at hu
  have hp : Profile q z B C H E :=
    ⟨fun u hpos => ge_of_tendsto (hq' u hpos) (Eventually.of_forall fun n =>
      (hf (i (j n))).nonneg u hpos), hz.2, h.words t q z ht htX hq⟩
  have hle : q v - z ≤ b := le_of_tendsto ((hq' v hv).sub htX)
    (Eventually.of_forall fun n => (hlow (i (j n))).le)
  linarith only [hle, hb, hu q z hp v hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
