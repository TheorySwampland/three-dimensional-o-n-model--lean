module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Inverse

/-! Column convergence for close linearizations on growing windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Asymptotics Filter Real Meet.Green Meet.Resolvent Meet.Trajectory
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ C K : ℝ} {l : Filter ι} {z z' : ι → ℤ → H}
    {A : ℤ → H × H × H →L[ℝ] G} {P : H →L[ℝ] X}


variable {L R : H →L[ℝ] G} {ρ : ℝ} {U V : ι → ℤ → H →L[ℝ] G}
    {n : ι → ℕ} {δ : ι → ℝ}

theorem drift {B : ι → H →L[ℝ] G} {u : ι → H} (hd : Tendsto δ l (𝓝 0))
    (hb : ∀ᶠ s in l, ‖B s‖ ≤ δ s) (hu : u =O[l] fun _ => (1:ℝ)) :
    Tendsto (fun s => B s (u s)) l (𝓝 0) := by
  have h := Meet.apply_bound (IsBigO.of_norm_eventuallyLE hb) hu
  exact h.trans_tendsto (by simpa using hd)

/-- Remove the entire neutral solution before applying the Green inverse.
The observing operator may differ from the central projection. -/
theorem detected [CompleteSpace H] [l.NeBot] {M : Mode L R P ρ K}
    (hm : Right M) {D : H →L[ℝ] X} (hD : ∀ x, D (M.anchor x) = x)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hz : Mild l z)
    (hc : ∃ x, Tendsto (fun s => D (z s 0)) l (𝓝 x))
    (he : ∀ i, ∃ y, Tendsto (fun s => R (z s (i+1)) - L (z s i)) l (𝓝 y))
    (j : ℤ) : ∃ x, Tendsto (fun s => z s j) l (𝓝 x) := by
  let w (s : ι) (i : ℤ) := z s i - M.anchor (P (z s 0))
  have hw : Mild l w := by
    obtain ⟨B,hB,hb⟩ := (hz.fixed 0).exists_pos
    refine (hz.norm.add (Mild.const l (‖M.anchor.comp P‖ * B))).mono ?_
    filter_upwards [hb.bound] with s hs i
    rw [norm_one,mul_one] at hs
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (((M.anchor.comp P).le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))))
  have hw₀ : ∃ x, Tendsto (fun s => P (w s 0)) l (𝓝 x) := by
    simp only [w,map_sub,hm.anchor,sub_self]
    exact ⟨0,tendsto_const_nhds⟩
  have hw₁ (i) : ∃ y, Tendsto (fun s => R (w s (i+1)) - L (w s i)) l (𝓝 y) := by
    simpa only [w,map_sub,hm.fixed,sub_sub_sub_cancel_right] using he i
  obtain ⟨x,hx⟩ := two_sided M hρ hK hw hw₀ hw₁ 0
  obtain ⟨y,hy⟩ := two_sided M hρ hK hw hw₀ hw₁ j
  obtain ⟨d,hd⟩ := hc
  have ht := hy.add (M.anchor.continuous.continuousAt.tendsto.comp
    (hd.sub (D.continuous.continuousAt.tendsto.comp hx)))
  exact ⟨_,ht.congr fun s => by simp only [w,Function.comp_apply,map_sub,hD,
    sub_sub_cancel,sub_add_cancel]⟩

/-- For the varying linearization use the same window estimate as the
finite inverse. At a fixed row it can be tested on a bounded column. -/
theorem varying [CompleteSpace H] [l.NeBot] {M : Mode L R P ρ K}
    (hm : Right M) {D : H →L[ℝ] X} (hD : ∀ x, D (M.anchor x) = x)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hn : Tendsto n l atTop)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (hz : Mild l z) (hc : ∃ x, Tendsto (fun s => D (z s 0)) l (𝓝 x))
    (hr : ∀ i, ∃ y, Tendsto (fun s => V s i (z s (i+1)) - U s i (z s i)) l (𝓝 y))
    (j : ℤ) : ∃ x, Tendsto (fun s => z s j) l (𝓝 x) := by
  refine detected hm hD hρ hK hz hc (fun i => ?_) j
  have h : ∀ᶠ s in l, ‖R - V s i‖ + ‖L - U s i‖ ≤ δ s := by
    filter_upwards [he,hn.eventually (eventually_ge_atTop i.natAbs)] with s hs hi
    exact hs.2 i (member.mpr hi)
  have hv := drift (B := fun s => R - V s i) hd
    (h.mono fun _ a => (le_add_of_nonneg_right (norm_nonneg _)).trans a) (hz.fixed (i+1))
  have hu := drift (B := fun s => L - U s i) hd
    (h.mono fun _ a => (le_add_of_nonneg_left (norm_nonneg _)).trans a) (hz.fixed i)
  obtain ⟨y,ht⟩ := hr i
  have hw := (ht.add hv).sub hu
  rw [add_zero,sub_zero] at hw
  refine ⟨y,hw.congr fun s => ?_⟩
  simp only [_root_.sub_apply]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
