module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Reverse

/-! Transfer a point from a successful intermediate trial to the
final stopping box. The height test reads the original path strictly
before that box, without any of the auxiliary tests in its weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Budget (Segment)
open NonGaussian.Height (point center center_near center_congr tile_mono enlarged
  enlarged_congr enlarged_nested enlarged_self screen first_append_iff first_cons)
open NonGaussian.Height.Normal (Form Pair cube coeff)
open NonGaussian.Height.Wave (Space Variation phi)
open NonGaussian.Height.Experiment (center_distance)

def tolerance (θ A : ℝ) := θ / (100000 * (A+1))

variable {α θ A K : ℝ} {s : Segment} {z : ℕ × ℕ}
    {n r B : ℕ} {I : Type} {loc : I → Site} {b i : I}
    {w : List I} {F : Space → ℝ} {D : Form}

theorem tolerance_bounds (hA : 0 ≤ A) (hθ : θ ∈ Set.Ioc (0:ℝ) (1/10000)) :
    0 < tolerance θ A ∧ tolerance θ A ≤ 1/32 ∧
      100000 * tolerance θ A ≤ θ ∧ 100000 * A * tolerance θ A ≤ θ := by
  have hp := hθ.1
  have h₀ : 0 < tolerance θ A := by unfold tolerance; positivity
  have he : 100000 * (A+1) * tolerance θ A = θ := by unfold tolerance; field_simp
  exact ⟨h₀,by linarith only [he,hθ.2,mul_nonneg hA h₀.le],
    by linarith only [he,mul_nonneg hA h₀.le],by linarith only [he,h₀]⟩

theorem Room.offset (h : Room α K (2^z.1) z.2 B n r) :
    2*(2:ℝ)^z.2 ≤ α*(2:ℝ)^z.1 := by
  have hs : 2*(2:ℝ)^z.2 ≤ r := by
    refine le_trans ?_ h.small
    exact mul_le_mul_of_nonneg_right (by linarith only [h.amp]) (by positivity)
  have h₀ := h.flat
  rw [Nat.cast_pow,Nat.cast_two] at h₀
  have hb : (2:ℝ) ≤ B := by exact_mod_cast h.width
  refine hs.trans (le_trans ?_ h₀)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hb])

theorem move_center (hA : 0 ≤ A) (hθ : θ ∈ Set.Ioc (0:ℝ) (1/10000))
    (hD : ‖D‖ = 1) (hu : s.u ≤ z.2)
    (hR : Room (tolerance θ A) K (2^z.1) z.2 B n r)
    (h : transverseAt loc D (tolerance θ A) z b i) :
    let w := point (loc i) - center s.u (loc b)
    0 < ‖w‖ ∧ -(θ/500)*‖w‖ ≤ D w ∧ A*(2:ℝ)^s.u < θ/100 * ‖w‖ := by
  intro w
  let v := point (loc i) - center z.2 (loc b)
  let a := tolerance θ A
  let t := (2:ℝ)^z.1
  have ht : 0 < t := by unfold t; positivity
  have hθ' := hθ.1
  obtain ⟨ha,hs,h₀,h₁⟩ := tolerance_bounds hA hθ
  have hl : t/16 ≤ ‖v‖ := by simpa only [Nat.cast_pow,Nat.cast_two] using h.2.1
  have hm : -a*t ≤ D v := by simpa only [Nat.cast_pow,Nat.cast_two] using h.2.2
  have hd : ‖v-w‖ ≤ a*t := by
    have he := center_distance hu (loc b)
    rw [dist_eq_norm_sub] at he
    unfold v w
    rw [sub_sub_sub_cancel_left]
    exact he.trans hR.offset
  have hw : t / 32 ≤ ‖w‖ := by
    have hs' : a ≤ 1/32 := hs
    linarith only [hl,(norm_sub_norm_le v w).trans hd,mul_le_mul_of_nonneg_right hs' ht.le]
  refine ⟨(by positivity : 0 < t / 32).trans_le hw,?_,?_⟩
  · have he := D.le_opNorm (v-w)
    rw [map_sub,hD,one_mul,Real.norm_eq_abs] at he
    have he' := (le_abs_self _).trans (he.trans hd)
    have hh : 100000*a ≤ θ := h₀
    linarith only [he',hm,mul_le_mul_of_nonneg_right hh ht.le,
      mul_le_mul_of_nonneg_left hw hθ'.le,mul_pos hθ' ht]
  have h₂ : (2:ℝ)^s.u ≤ a*t := (NonGaussian.Height.dyadic_le hu).trans
    ((le_mul_of_one_le_left (by positivity) one_le_two).trans hR.offset)
  have hh : 100000*A*a ≤ θ := h₁
  linarith only [mul_le_mul_of_nonneg_left h₂ hA,mul_le_mul_of_nonneg_right hh ht.le,
    mul_le_mul_of_nonneg_left hw hθ'.le,mul_pos hθ' ht]


theorem excludes (hA : 0 ≤ A) (hθ : θ ∈ Set.Ioc (0:ℝ) (1/10000))
    (hF : Variation F s.v (θ/10000)) (hu : s.u ≤ z.2) (hz : z.2 ≤ z.1)
    (hv : z.1 ≤ s.v) (hR : Room (tolerance θ A) K (2^z.1) z.2 B n r)
    (he : seen loc K (unit (fderiv ℝ F (center s.v (loc b)))) (tolerance θ A) z b w) :
    ∃ p : Pair, ∀ q ∈ Metric.ball p (1/10000:ℝ), q ∈ cube ∧
      ¬screen loc K A s (F ∘ phi (coeff q) θ (2^s.v)) ‖fderiv ℝ F (center s.v (loc b))‖
        (loc b) w := by
  obtain ⟨u,j,v,rfl,hp,hj,ht⟩ := he
  let X := point (loc j)
  let Y := center s.u (loc b)
  let C := center s.v (loc b)
  let t := (2:ℝ)^s.v
  have ht' : 0 < t := by unfold t; positivity
  have hcell := tile_mono hv ht.1
  have hx : ‖X-C‖ ≤ t := by
    unfold X C
    rw [← center_congr hcell]
    exact center_near _ _
  have hy : ‖Y-C‖ ≤ 2*t := by
    rw [← dist_eq_norm_sub]
    exact center_distance (hu.trans (hz.trans hv)) _
  have hg : ‖X-Y‖ ≤ 3*t := by
    rw [norm_sub_rev] at hy
    exact (norm_sub_le_norm_sub_add_norm_sub _ C _).trans ((add_le_add hx hy).trans_eq (by ring))
  have hB := hF.pos (center s.v (loc b))
  obtain ⟨h₀,h₁,h₂⟩ := move_center hA hθ (unit_norm hB) hu hR ht
  obtain ⟨p,hq⟩ := turn hF hθ (hx.trans (by linarith only [ht'])) hy h₀ hg h₁
  refine ⟨p,fun q hq' => ⟨(hq q hq').1,fun hs => ?_⟩⟩
  have hpre (i) (hi : i ∈ u) : ¬ enlarged K s.u (loc b) (loc i) :=
    fun h => hp i hi (enlarged_nested hR.amp hu h)
  rw [screen,first_append_iff hpre,first_cons] at hs
  have hh := (hs.2.resolve_left (fun h => hj (enlarged_nested hR.amp hu h))).1
    ((enlarged_congr hcell).mp (enlarged_self (by norm_num) _ _))
  exact (not_lt_of_ge (sub_le_iff_le_add'.mpr hh))
    ((mul_lt_mul_of_pos_right h₂ hB).trans_le (hq q hq').2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
