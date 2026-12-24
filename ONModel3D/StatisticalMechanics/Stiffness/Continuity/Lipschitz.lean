module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Gap
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Transform
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Extract

/-! Peaks multiplied by one plus a character that changes sign over the half
period. They read a single value. If the mixed densities are tame, moving
the center along the normal changes the reading at a bounded rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped ComplexConjugate Topology

variable {F : Frame} {G : Torus → ℝ} {u u' : Torus}

/-- The reading of a density by a marked peak centered at `u`. -/
def marked (F : Frame) (e : Site) (N : ℕ) (u : Torus) (G : Torus → ℝ) : ℝ :=
  ∫ t, F.peak N (t - u) * ((1 + (wave e (t - u)).re) * G t) ∂haar

theorem mark_split (y z : ℂ) (hz : ‖z‖ < 1) :
    (1 + y.re) * disk z = 1 + (2 * (z * (1 - z)⁻¹) + y * (1 - z)⁻¹ +
      conj y * z * (1 - z)⁻¹).re := by
  have hn := one_sub_ne_zero hz
  have hd : (2:ℂ) * (1 - z)⁻¹ - 1 = 1 + 2 * (z * (1 - z)⁻¹) := by
    field_simp
    ring
  have hy : y * (1 - z)⁻¹ = y + y * (z * (1 - z)⁻¹) := by
    field_simp
    ring
  rw [disk,hd,hy,mul_assoc (conj y)]
  simp only [Complex.add_re,Complex.mul_re,Complex.one_re,Complex.re_ofNat,Complex.im_ofNat,
    Complex.conj_re,Complex.conj_im]
  ring

/-- The resolvent integral with an additional character. -/
def modeIntegral (F : Frame) (N : ℕ) (u : Torus) (G : Torus → ℝ) (x : Site) (w : ℂ) : ℂ :=
  ∫ t, (1 - w * wave F.normal.v t)⁻¹ *
    (wave x t * ((F.bump N (t - u) * G t : ℝ) : ℂ)) ∂haar

theorem integrable_bump (hG : Integrable G haar) (N : ℕ) (u : Torus) :
    Integrable (fun t => F.bump N (t - u) * G t) haar := by
  have hc : Continuous fun t => F.bump N (t - u) :=
    (F.continuous_bump N).comp (continuous_id.sub continuous_const)
  obtain ⟨M,hM⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact hG.bdd_mul hc.aestronglyMeasurable (.of_forall fun t => hM _ (Set.mem_range_self t))

theorem integrable_mode (hG : Integrable G haar) (N : ℕ) (u : Torus) (x : Site) {w : ℂ}
    (hw : ‖w‖ < 1) : Integrable (fun t => (1 - w * wave F.normal.v t)⁻¹ *
      (wave x t * ((F.bump N (t - u) * G t : ℝ) : ℂ))) haar := by
  obtain ⟨M,hM⟩ := (isCompact_range (continuous_resolvent hw F.normal.v)).isBounded.exists_norm_le
  exact (integrable_wave_mul (integrable_bump hG N u).ofReal x).bdd_mul
    (continuous_resolvent hw _).aestronglyMeasurable
    (.of_forall fun t => hM _ (Set.mem_range_self t))

theorem marked_eq (hG : Integrable G haar) (e : Site) (N : ℕ) (u : Torus) :
    marked F e N u G = (∫ t, F.bump N (t - u) * G t ∂haar) +
      (2 * ((radius N * conj (wave F.normal.v u)) *
          modeIntegral F N u G F.normal.v (radius N * conj (wave F.normal.v u))) +
        conj (wave e u) * modeIntegral F N u G e (radius N * conj (wave F.normal.v u)) +
        (wave e u * (radius N * conj (wave F.normal.v u))) *
          modeIntegral F N u G (F.normal.v - e) (radius N * conj (wave F.normal.v u))).re := by
  let w : ℂ := radius N * conj (wave F.normal.v u)
  have hw : ‖w‖ < 1 := norm_center N F.normal.v u
  let I (x : Site) (t : Torus) : ℂ := (1 - w * wave F.normal.v t)⁻¹ *
    (wave x t * ((F.bump N (t - u) * G t : ℝ) : ℂ))
  have hI (x : Site) : Integrable (I x) haar := integrable_mode hG N u x hw
  let J (t : Torus) : ℂ := 2 * (w * I F.normal.v t) + conj (wave e u) * I e t +
    (wave e u * w) * I (F.normal.v - e) t
  have h1 : Integrable (fun t => 2 * (w * I F.normal.v t)) haar :=
    ((hI _).const_mul w).const_mul 2
  have h2 : Integrable (fun t => conj (wave e u) * I e t) haar := (hI _).const_mul _
  have h3 : Integrable (fun t => (wave e u * w) * I (F.normal.v - e) t) haar := (hI _).const_mul _
  have hJ : Integrable J haar := (h1.add h2).add h3
  have he (t : Torus) : F.peak N (t - u) * ((1 + (wave e (t - u)).re) * G t) =
      F.bump N (t - u) * G t + (J t).re := by
    have hs := mark_split (wave e (t - u)) (w * wave F.normal.v t) (norm_resolvent_lt hw t)
    have hj : J t = (2 * (w * wave F.normal.v t * (1 - w * wave F.normal.v t)⁻¹) +
        wave e (t - u) * (1 - w * wave F.normal.v t)⁻¹ +
        conj (wave e (t - u)) * (w * wave F.normal.v t) * (1 - w * wave F.normal.v t)⁻¹) *
          ((F.bump N (t - u) * G t : ℝ) : ℂ) := by
      simp only [J,I]
      rw [sub_eq_add_neg F.normal.v e,wave_add,wave_neg,wave_sub_right e,map_mul,Complex.conj_conj]
      ring
    rw [hj,Complex.re_mul_ofReal,F.peak_sub]
    linear_combination (F.bump N (t - u) * G t) * hs
  unfold marked
  simp only [he]
  refine (integral_add (integrable_bump hG N u) hJ.re).trans (congrArg₂ (· + ·) rfl ?_)
  refine (integral_re hJ).trans (congrArg Complex.re ?_)
  refine (integral_add (h1.add h2) h3).trans ?_
  refine congrArg₂ (· + ·) ((integral_add h1 h2).trans ?_) (integral_const_mul _ _)
  refine congrArg₂ (· + ·) ?_ (integral_const_mul _ _)
  rw [integral_const_mul,integral_const_mul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
