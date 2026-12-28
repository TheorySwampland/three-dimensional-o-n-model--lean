module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! # Analytic continuation past a fixed shell by expansion and common translation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {m : ℕ} {y : Config 2 m} {t h : ℝ}

namespace Extend

private def swing (x : Point 2) : Point 2 := ![-x 2, x 1, x 0]

private theorem swing_radius (x : Point 2) : radius (swing x) = radius x := by
  unfold radius
  apply congrArg Real.sqrt
  simp [Fin.sum_univ_succ, swing]
  ring

private theorem escape (hy : ∀ a, y a ≠ 0) :
    ∃ (w : Point 2) (r : ℝ), 0 < r ∧
      (∀ s : ℝ, 0 ≤ s → ∀ a, r < radius (Magnetic.drift w y s a)) ∧
      (∀ h : ℝ, ∀ᶠ s : ℝ in atTop, ∀ a, h < Magnetic.drift w y s a 2) := by
  have hx (a) : (swing ∘ y) a ≠ 0 := by
    intro he
    have hp := Geometry.radius_pos (hy a)
    rw [← swing_radius (y a), show swing (y a) = 0 from he] at hp
    simp [radius] at hp
  obtain ⟨z,r,hr,hz,hf⟩ := Magnetic.exists_drift 0 hx
  let w : Point 2 := ![z 2,z 1,-z 0]
  have he (s : ℝ) (a : Fin m) :
      swing (Magnetic.drift w y s a) = Magnetic.drift z (swing ∘ y) s a := by
    funext b
    fin_cases b <;> simp [swing,w,Magnetic.drift]
    ring
  refine ⟨w,r,hr,?_,?_⟩
  · intro s hs a
    rw [← swing_radius, he]
    simpa only [sub_zero] using hz s hs a
  intro h
  filter_upwards [hf (-h)] with s hs a
  have ht := hs a
  rw [← he] at ht
  exact neg_lt_neg_iff.mp ht

private theorem identity {F G : ℝ → ℝ} {a : ℝ}
    (hF : ∀ s, a ≤ s → AnalyticAt ℝ F s) (hG : ∀ s, a ≤ s → AnalyticAt ℝ G s)
    (he : F =ᶠ[atTop] G) : F a = G a := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp he
  obtain ⟨s,hs⟩ := exists_gt (max a b)
  obtain ⟨has,hbs⟩ := max_lt_iff.mp hs
  have hu : F =ᶠ[𝓝 s] G := by
    filter_upwards [Ioi_mem_nhds hbs] with t ht
    exact hb t (le_of_lt ht)
  have hf : AnalyticOnNhd ℝ F (Set.Ici a) := hF
  exact hf.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_Ici
    (show s ∈ Set.Ici a from has.le) hu (show a ∈ Set.Ici a from le_rfl)

/-- Keeping the radius fixed, extend from one half-space to the whole exterior.
The initial expansion makes the entire translation line avoid the shell. -/
theorem exterior {F G : Config 2 m → ℝ} (ht : 0 < t) (hh : 0 < h)
    (hy : Function.Injective y) (hsep : ∀ a, 2*t < radius (y a))
    (ha : ∀ (p : ℝ → Config 2 m) (s : ℝ), AnalyticAt ℝ p s → Function.Injective (p s) →
      (∀ a, 2*t < radius (p s a)) →
      AnalyticAt ℝ (fun u => F (p u)) s ∧ AnalyticAt ℝ (fun u => G (p u)) s)
    (he : ∀ x : Config 2 m, Function.Injective x → (∀ a, h < x a 2) → F x = G x) :
    F y = G y := by
  have hn (a) : y a ≠ 0 := by
    intro hz
    have hi := hsep a
    rw [hz] at hi
    simp [radius] at hi
    linarith
  obtain ⟨w,r,hr,haway,hfar⟩ := escape hn
  have hu (p : ℝ → Config 2 m) (q : ℝ)
      (hp : ∀ s, q ≤ s → AnalyticAt ℝ p s)
      (hi : ∀ s, q ≤ s → Function.Injective (p s))
      (hs : ∀ s, q ≤ s → ∀ a, 2*t < radius (p s a))
      (hb : ∀ᶠ s in atTop, F (p s) = G (p s)) : F (p q) = G (p q) := by
    have hl (s) (hs' : q ≤ s) := ha p s (hp s hs') (hi s hs') (hs s hs')
    exact identity (F := fun s => F (p s)) (G := fun s => G (p s))
      (fun s h => (hl s h).1) (fun s h => (hl s h).2) hb
  have hin {x : Config 2 m} {c : ℝ} (hc : 1 ≤ c) (hx : Function.Injective x) :
      Function.Injective (c • x) := by
    intro a b heq
    exact hx (smul_right_injective (Point 2) (by linarith : c ≠ 0) heq)
  suffices h : F ((1:ℝ) • y) = G ((1:ℝ) • y) by simpa only [one_smul] using h
  refine hu (fun c => c • y) 1 (fun _ _ => analyticAt_id.smul analyticAt_const)
    (fun _ hc => hin hc hy) ?_ ?_
  · intro c hc a
    rw [Pi.smul_apply, Geometry.radius_smul (by linarith : 0 ≤ c)]
    exact (hsep a).trans_le (le_mul_of_one_le_left (Geometry.radius_pos (hn a)).le hc)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_gt_atTop (2*t / r)] with c hc hcr
  have hp : 0 < c := zero_lt_one.trans_le hc
  have h₀ : Magnetic.drift w y 0 = y := by ext a; simp [Magnetic.drift]
  have hi (s : ℝ) := hin hc (Magnetic.drift_injective w hy s)
  rw [← h₀]
  refine hu (fun s => c • Magnetic.drift w y s) 0
    (fun s _ => (analyticAt_const (v:=c)).smul (Magnetic.drift_analytic w y s)) (fun s _ => hi s) ?_ ?_
  · intro s hs a
    rw [Pi.smul_apply, Geometry.radius_smul hp.le]
    exact ((div_lt_iff₀ hr).mp hcr).trans (mul_lt_mul_of_pos_left (haway s hs a) hp)
  filter_upwards [hfar h] with s hs
  refine he _ (hi s) fun a => ?_
  change h < c * Magnetic.drift w y s a 2
  exact (hs a).trans_le (le_mul_of_one_le_left (hh.trans (hs a)).le hc)

end Extend

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
