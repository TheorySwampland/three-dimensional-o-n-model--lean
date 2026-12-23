module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Source

/-! Multiplying a directional derivative by the inert coordinate keeps the degree. A real multiple of it can be added to a stable polynomial, because the residues of the quotient have a common sign. Two opposite multiples give the quadratic tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt

open Polynomial Filter Set
open scoped Topology
open StatisticalMechanics.LeeYang
open Pole (Resolves)
open Truncation (StableAt nonreal sub_ne imaginary)
open MvPolynomial (affineLineRestriction)
variable {p q : ℝ[X]} {d : ℕ}
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N}
  {P : MvPolynomial (Axis J N) ℝ} {e w x : Axis J N → ℝ}

/-- A polynomial stays real-rooted after adding any real multiple of a
polynomial which it resolves with nonnegative residues. -/
theorem splits_shift (hs : p.Splits) (hp : p ≠ 0) (h : Resolves p q) (c : ℝ) :
    (p + C c * q).Splits := by
  by_cases hz : p + C c * q = 0
  · rw [hz]; exact Splits.zero
  obtain ⟨w,hw,he⟩ := h
  refine (splits_iff_complex_roots hz).mpr fun z hr => ?_
  by_contra hn
  have h₀ := nonreal hs hp hn
  have hr' : Truncation.read p z + (c:ℂ) * Truncation.read q z = 0 := by
    change Polynomial.aeval z (p + C c * q) = 0 at hr
    rwa [map_add,map_mul,aeval_C,Complex.coe_algebraMap] at hr
  have hd : (c:ℂ) * (Truncation.read q z / Truncation.read p z) = -1 := by
    rw [mul_div_assoc',div_eq_iff h₀,neg_one_mul]
    exact eq_neg_of_add_eq_zero_right hr'
  have hi := congrArg Complex.im hd
  rw [Complex.im_ofReal_mul,Complex.neg_im,Complex.one_im,neg_zero] at hi
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hd
  have hj := imaginary hs hp he hn
  rw [(mul_eq_zero.mp hi).resolve_left hc,eq_comm,neg_eq_zero,mul_eq_zero] at hj
  have hw0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a ha => div_nonneg (hw a ha) (Complex.normSq_nonneg (z-a)))).mp (hj.resolve_left hn)
  have hq : q = 0 := by
    rw [he]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [(div_eq_zero_iff.mp (hw0 a ha)).resolve_right
      (Complex.normSq_pos.mpr (sub_ne hn a)).ne',map_zero,zero_mul]
  rw [hq] at hr'
  exact h₀ (by simpa [Truncation.read] using hr')

/-- The first order tilt keeps homogeneity through the inert coordinate. -/
def shear (r : ℝ) (w : Axis J N → ℝ) (P : MvPolynomial (Axis J N) ℝ) :=
  P + MvPolynomial.C r * (MvPolynomial.X none * dir w P)

theorem line_shear (he : e none = 0) (r : ℝ) (w x : Axis J N → ℝ)
    (P : MvPolynomial (Axis J N) ℝ) :
    affineLineRestriction x e (shear r w P) =
      affineLineRestriction x e P + C (r * x none) * affineLineRestriction x e (dir w P) := by
  rw [shear,line_add,line_mul,line_mul,line_C,line_X,he,map_zero,zero_mul,add_zero,
    ← mul_assoc,← map_mul]

theorem StableAt.shear (h : StableAt i d P) (hd : 0 < d) (hw : w ∈ future J i) (r : ℝ) :
    StableAt i d (Tilt.shear r w P) := by
  refine ⟨h.1.add ?_,fun e he => ⟨?_,fun x => ?_⟩⟩
  · have hh := (MvPolynomial.isHomogeneous_C (Axis J N) r).mul
      ((MvPolynomial.isHomogeneous_X ℝ (none : Axis J N)).mul (dir_homogeneous w h.1))
    rwa [show 0 + (1 + (d-1)) = d by omega] at hh
  · simpa [Tilt.shear,he.1] using (h.2 e he).1
  rw [line_shear he.1]
  exact splits_shift ((h.2 e he).2 x) (line_ne_zero h.1 (h.2 e he) x) (h.resolves hd he hw x) _

/-- The quadratic tilt in one direction. -/
def tilt (w : Axis J N → ℝ) (P : MvPolynomial (Axis J N) ℝ) :=
  P + -(MvPolynomial.X none ^ 2) * dir w (dir w P)

theorem tilt_eq (hw : w none = 0) (P : MvPolynomial (Axis J N) ℝ) :
    tilt w P = shear (-1) w (shear 1 w P) := by
  simp only [shear,tilt,map_one,map_neg,one_mul,neg_mul,dir_add,dir_mul,dir_X,hw,map_zero,
    zero_mul,zero_add]
  ring

theorem StableAt.tilt (h : StableAt i d P) (hd : 0 < d) (hw : w ∈ future J i) :
    StableAt i d (Tilt.tilt w P) := by
  rw [tilt_eq hw.1]
  exact StableAt.shear (StableAt.shear h hd hw 1) hd hw (-1)

def tilts (l : List (Axis J N → ℝ)) (P : MvPolynomial (Axis J N) ℝ) := l.foldr tilt P

theorem StableAt.tilts (h : StableAt i d P) (hd : 0 < d) {l : List (Axis J N → ℝ)}
    (hl : ∀ v ∈ l, v ∈ future J i) : StableAt i d (Tilt.tilts l P) := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    exact StableAt.tilt (ih fun u hu => hl u (List.mem_cons_of_mem v hu)) hd
      (hl v (List.mem_cons_self ..))

/-- Rayleigh comparison at every real point, including the zeros of the polynomial. -/
theorem StableAt.rayleigh (h : StableAt i d P) (he : e ∈ future J i) (hw : w ∈ future J i)
    (x : Axis J N → ℝ) :
    MvPolynomial.eval x (dir e (dir w P)) * MvPolynomial.eval x P ≤
      MvPolynomial.eval x (dir w P) * MvPolynomial.eval x (dir e P) := by
  have hc (Q : MvPolynomial (Axis J N) ℝ) :
      Tendsto (fun t : ℝ => MvPolynomial.eval (x+t • e) Q) (𝓝[≠] 0) (𝓝 (MvPolynomial.eval x Q)) := by
    have hh := (Q.continuous_eval.comp (show Continuous fun t : ℝ => x+t • e from
      continuous_const.add (continuous_id.smul continuous_const))).tendsto 0
    simp only [Function.comp_def,zero_smul,add_zero] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, MvPolynomial.eval (x+t • e) P ≠ 0 := by
    have hz := line_ne_zero h.1 (h.2 e he) x
    filter_upwards [(Polynomial.eventually_eval_ne_zero_cofinite hz).filter_mono
      (nhdsNE_le_cofinite (a := (0:ℝ)))] with t ht
    rwa [line_eval] at ht
  refine le_of_tendsto_of_tendsto ((hc _).mul (hc _)) ((hc _).mul (hc _)) (hn.mono fun t ht => ?_)
  exact rayleigh_pair h.1 (fun _ _ hr ht => h.2 _ (future_add (future_smul hw hr)
    (future_smul he ht))) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt
end
