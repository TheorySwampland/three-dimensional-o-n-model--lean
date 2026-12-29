module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the joint time strip from two bounded spectral tubes and their common displacement grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Corner

open Filter Metric Set

variable {a b d p q δ : ℝ} {N : ℕ} {F G : Triple → ℂ}

/-- The two time coordinates correspond to opposite choices of the first two axes. -/
def agree (a b δ : ℝ) (N : ℕ) (F G : Triple → ℂ) : Prop :=
  ∀ i j l : ℕ, 0 < l → (l:ℝ) ≤ (1/2)*(N:ℝ) →
    ‖F (node a b N i j l) - G (node b a N j i l)‖ ≤ Real.exp (-δ*(N:ℝ))

private def transpose (G : Triple → ℂ) (u : Triple) := G (u.2.1,u.1,u.2.2)

private theorem Room.of_sum (hp : 0 < p) {z w s : ℂ}
    (h : p*(|w.im|+|s.im|) ≤ z.re) : Room p z w s := by
  unfold Room
  refine (mul_le_mul_of_nonneg_left ?_ hp.le).trans h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hm := mul_nonneg (abs_nonneg w.im) (abs_nonneg s.im)
  rw [add_sq,sq_abs,sq_abs]
  linarith only [hm]

private theorem Room.mono (h : q ≤ p) {z w s : ℂ} (h' : Room p z w s) :
    Room q z w s :=
  (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans h'

private theorem comparison {K : Set (ℂ × ℂ)} (hp : 0 < p) (hδ : 0 < δ)
    (ha : 0 < a) (hb : 0 < b) (hk : IsCompact K)
    (hku : ∀ u ∈ K, Sharp.Rapidity.shared p u.1 u.2) :
    ∃ γ h : ℝ, 0 < γ ∧ 0 < h ∧ ∀ᶠ N : ℕ in atTop, ∀ F G : Triple → ℂ,
      Tube p F → Tube p G → agree a b δ N F G → ∀ (r : ℝ) (s ζ : ℂ), ‖s‖ ≤ h → ‖ζ‖ ≤ 1 →
      (z a r ζ, w b r ζ) ∈ K →
        ‖disk F a b r s ζ - disk (transpose G) a b r s ζ‖ ≤ Real.exp (-γ*(N:ℝ)) := by
  obtain ⟨γ,t,hγ,ht,hcmp⟩ := overlap hp hδ ha hb hk hku
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (continuousOn_P ha hb)
  let B' := max B 1
  have hB' := zero_lt_one.trans_le (le_max_right B 1)
  refine ⟨γ,t/B',hγ,div_pos ht hB',?_⟩
  filter_upwards [hcmp] with N hN F G hF hG h r s ζ hs hζ hm
  have ht' : ‖s*P a b ζ‖ ≤ t := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)).trans ((le_div_iff₀ hB').mp hs)
    exact (hB ζ (by rwa [mem_closedBall,dist_zero_right])).trans (le_max_left _ _)
  refine hN (fun u v s => F (u,v,s) - G (v,u,s)) ?_ ?_ ?_ _ hm (s*P a b ζ) ht'
  · intro u v s hu hv hs
    exact (hF.entire.comp (hu.prodMk (hv.prodMk hs))).sub
      (hG.entire.comp (hv.prodMk (hu.prodMk hs)))
  · intro u v s hu hv
    exact (norm_sub_le _ _).trans ((add_le_add (hF.bound _ _ _ (Room.of_sum hp hu))
      (hG.bound _ _ _ (Room.of_sum hp hv))).trans_eq one_add_one_eq_two)
  · intro i j l hl ht
    simpa only [node,Int.cast_natCast] using h i j l hl ht

/-- Two lattice charts recover a bounded time strip of any height below the Euclidean gap. -/
theorem merge (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : d < distance a b) :
    ∃ p : ℝ, 1 < p ∧ ∀ δ : ℝ, 0 < δ →
      ∃ h γ C : ℝ, 0 < h ∧ h ≤ 1/2 ∧ 0 < γ ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ F G : Triple → ℂ,
        Tube p F → Tube p G → agree a b δ N F G →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
          (∀ s : ℂ, |s.re| ≤ h → |s.im| ≤ d → ‖f s‖ ≤ 1) ∧
          ∀ s : ℂ, ‖s‖ ≤ h → ‖f s - G (b,a,s)‖ ≤ C*Real.exp (-γ*(N:ℝ)) := by
  obtain ⟨r,θ,hr,hr',ht,ht',hx,hy,he,he'⟩ := arc ha hb hd h
  obtain ⟨p,u,hp,hu,hm⟩ := margin ha hb hd hr hr' ht ht' hx hy
  have hr₀ := (div_pos hd (distance_pos ha)).trans hr
  obtain ⟨q,ρ,hq,hqp,hρ,hρ',K,hk,hku,hsmall,hside⟩ :=
    radial ha hb hr₀ hr' hp he he'
  refine ⟨q,hq,fun δ hδ => ?_⟩
  obtain ⟨γ,v,hγ,hv,hcmp⟩ := comparison (zero_lt_one.trans hq) hδ ha hb hk hku
  obtain ⟨C,hC,hcenter⟩ := contour_center ha hb ht ht' hρ hρ'
  let h₀ := min (min u v) (1/2)
  have hh : 0 < h₀ := lt_min (lt_min hu hv) (half_pos one_pos)
  have hh' : h₀ ≤ min u v := min_le_left _ _
  refine ⟨h₀,γ,C,hh,min_le_right _ _,hγ,hC,?_⟩
  filter_upwards [hcmp] with N hN F G hF hG hag
  have hdG : Differentiable ℂ (transpose G) := hG.entire.comp
    (show Differentiable ℂ (fun u : Triple => (u.2.1,u.1,u.2.2)) by fun_prop)
  refine ⟨_,contour_entire ha hb hF.entire hdG r θ,?_,?_⟩
  · intro s hs hsi
    obtain ⟨h₁,h₂⟩ := hm s ((hs.trans hh').trans (min_le_left _ _)) hsi
    exact contour_bound ht ht'
      (fun t h => hF.bound _ _ _ (Room.mono hqp (h₁ t h)))
      (fun t h => hG.bound _ _ _ (Room.mono hqp (h₂ t h)))
  intro s hs
  have hc := hN F G hF hG hag r s
  have hsv := (hs.trans hh').trans (min_le_right _ _)
  refine hcenter F (transpose G) r s _ hF.entire hdG (Real.exp_pos _).le
    (fun ζ hz => hc ζ hsv (hz.trans hρ'.le) (hsmall ζ hz)) (fun x hxx t hθ => ?_)
  apply hc _ hsv _ (hside x hxx t hθ)
  rw [norm_mul,circle_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hρ.trans_le hxx.1)]
  exact hxx.2

end Corner

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
