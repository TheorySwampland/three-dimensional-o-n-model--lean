module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Average
import Mathlib.Tactic.Linarith

/-! The same damped operators are obtained by first sending the clip
heights to infinity at fixed smearing width and then shrinking that
width. Thus a vanishing matrix element for the time averages vanishes
also on the unsmeared Euclidean word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Complex Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ}

private theorem select_depth (f : ℕ → ℕ → ℂ)
    (h : ∀ m, Tendsto (f m) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun m => f m (n m)) atTop (𝓝 0) := by
  have hm (m : ℕ) : ∃ n, m ≤ n ∧ ‖f m n‖ < 1/((m:ℝ)+1) := by
    obtain ⟨n,h₁,h₂⟩ := ((eventually_ge_atTop m).and
      ((tendsto_zero_iff_norm_tendsto_zero.mp (h m)).eventually
        (gt_mem_nhds (by positivity : 0 < 1/((m:ℝ)+1))))).exists
    exact ⟨n,h₁,h₂⟩
  choose n hn he using hm
  exact ⟨n,tendsto_atTop_mono hn tendsto_id,tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun m => (he m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩

omit [CompleteSpace E] in
private theorem chain_limit (z : Fin k → ℂ)
    {B : ℕ → Fin k → E →L[ℂ] E} {D : Fin k → E →L[ℂ] E}
    (h : ∀ i, ∀ x : ℕ → E, ∀ y : E, Tendsto x atTop (𝓝 y) →
      Tendsto (fun m => B m i (x m)) atTop (𝓝 (D i y))) :
    Tendsto (fun m => chain C Ω k z (B m)) atTop (𝓝 (chain C Ω k z D)) := by
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have ht := ih (Fin.tail z) (B := fun m => Fin.tail (B m))
      (D := Fin.tail D) (fun i => h i.succ)
    exact ((C (z 0)).continuous.tendsto _).comp (h 0 _ _ ht)

theorem Clock.remove_average (h : Clock C Ω) {z : Fin k → ℂ} (hz : ∀ i, 0 < (z i).im)
    {B : ℕ → Fin k → E →L[ℂ] E} {u : E}
    (hb : ∀ i, ∀ s > (0:ℝ), ∃ L, Tendsto (fun n => damp C s (B n i)) atTop (𝓝 L))
    (hw : ∀ m, Tendsto (fun n => ⟪u,chain C Ω k z (fun i =>
      average h (slab_smooth_time m).continuous (slab_compact_time m) (B n i))⟫_ℂ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ⟪u,chain C Ω k z (B n)⟫_ℂ) atTop (𝓝 0) := by
  have hs : ∃ s > (0:ℝ), ∀ i, 2*s ≤ (z i).im := by
    have ha (i) : ∀ᶠ s in 𝓝[>] (0:ℝ), 2*s ≤ (z i).im := by
      have ht : ContinuousAt (fun s : ℝ => 2*s) 0 := by fun_prop
      exact (ht.tendsto.mono_left nhdsWithin_le_nhds).eventually_le_const
        (by simpa using hz i)
    exact (eventually_mem_nhdsWithin.and (eventually_all.mpr ha)).exists
  obtain ⟨s,hs,hgap⟩ := hs
  choose L hL using fun i => hb i s hs
  let w i := z i - 2*(s:ℂ)*I
  let F := (innerSL ℂ u).comp (C ((s:ℂ)*I))
  let D (n : ℕ) (i : Fin k) := damp C s (B n i)
  have h₁ := (F.continuous.tendsto _).comp
    (chain_limit (C := C) (Ω := Ω) w (B := D) (D := L)
      (fun i _ _ hx => moving_apply (hL i) hx))
  obtain ⟨n,hn,h₀⟩ := select_depth _ hw
  let A (m : ℕ) (i : Fin k) :=
    average h (slab_smooth_time m).continuous (slab_compact_time m) (D (n m) i)
  have h₂ := (F.continuous.tendsto _).comp
    (chain_limit (C := C) (Ω := Ω) w (B := A) (D := L)
      (fun i _ _ hx => h.moving_average ((hL i).comp hn) hx))
  have h₃ : Tendsto (fun m => F (chain C Ω k w (A m))) atTop (𝓝 0) := by
    refine h₀.congr fun m => ?_
    rw [h.split_chain hs.le z _ hgap]
    simp only [h.damp_average _ _ _ hs]
    rfl
  rw [← tendsto_nhds_unique h₂ h₃]
  refine h₁.congr fun m => ?_
  rw [h.split_chain hs.le z _ hgap]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
