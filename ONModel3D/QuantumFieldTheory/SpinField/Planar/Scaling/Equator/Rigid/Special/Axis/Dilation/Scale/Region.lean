module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Scale.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The modular group of the future cone is a dilation of the whole net. It
rescales every translation. It moves a small double cone into a double cone
of comparable size, and small double cones generate the algebra of an open
region, so every open region is moved to the rescaled region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open UniqueCFT.Modular.Table (translation translate_eq)
open Complex Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ r a b : ℝ} {p q : Point} {x : E}

/-- The modular unitaries of the future cone. -/
def dilation (h : StandardAt (G.net.alg forward) G.vacuum) (r : ℝ) : Motion E :=
  unitary (standard h.1 h.2) r

theorem dilation_apply (h : StandardAt (G.net.alg forward) G.vacuum) (r : ℝ) (x : E) :
    dilation h r x = motion (standard h.1 h.2) r x := rfl

theorem dilation_vacuum (h : StandardAt (G.net.alg forward) G.vacuum) (r : ℝ) :
    dilation h r G.vacuum = G.vacuum := unitary_vacuum h.1 h.2 r

private def ray (T : Translation E) (q : Point) : Flow (Motion E) where
  atTime t := translation T (t • q)
  add s t := by
    apply LinearIsometryEquiv.ext
    intro x
    change T.op ((s+t) • q) x = (T.op (s • q) * T.op (t • q)) x
    rw [add_smul, T.add]

private theorem ray_scale (S : Space G T R) (h : StandardAt (G.net.alg forward) G.vacuum)
    (hf : Future T q) (hq : ‖position q‖ ≤ time q) (r t : ℝ) (x : E) :
    dilation h r (T.op (t • q) x) = T.op (Real.exp r • (t • q)) (dilation h r x) := by
  obtain ⟨A,hA⟩ := hf
  have he (t : ℝ) (x : E) : A.act t x = ray T q t x := DFunLike.congr_fun (hA t) x
  have hi (t : ℝ) (ht : 0 ≤ t) : conjugate (ray T q t) (G.net.alg forward) ≤ G.net.alg forward := by
    change conjugate (translation T (t • q)) _ ≤ _
    rw [translate_eq S.covariant]
    apply G.net.mono
    rintro _ ⟨p,hp,rfl⟩
    have h₁ : position (p + t • q) = position p + (t:ℂ) * position q := by
      apply Complex.ext
      · simp [position]
      · simp [position]
        ring
    have h₂ : time (p + t • q) = time p + t * time q := by simp [time]; ring
    change ‖position (p + t • q)‖ < time (p + t • q)
    rw [h₁, h₂]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht]
    linarith [show ‖position p‖ < time p from hp, mul_le_mul_of_nonneg_left hq ht]
  have hs := borchers_scale h.1 h.2 he (fun _ => S.fixed _) hi (Real.exp_pos r) t
  rw [Real.log_exp] at hs
  rw [smul_smul]
  exact DFunLike.congr_fun hs x

/-- The dilation rescales every spacetime translation. -/
theorem dilation_translate (S : Space G T R) (h : StandardAt (G.net.alg forward) G.vacuum)
    (r : ℝ) (p : Point) (x : E) :
    dilation h r (T.op p x) = T.op (Real.exp r • p) (dilation h r x) := by
  have h₁ := ray_scale S h (q := Axes.first) S.future_first (by
    rw [show position Axes.first = ((1/4:ℝ):ℂ) * I by
      apply Complex.ext
      · simp [position, Axes.first]
      · simp [position, Axes.first]
        norm_num,
      show time Axes.first = 1/4 by simp [time, Axes.first]; norm_num, norm_mul, norm_real, norm_I]
    norm_num)
  have h₂ := ray_scale S h (q := Axes.second) S.future_second (by
    rw [show position Axes.second = ((1/4:ℝ):ℂ) by
      apply Complex.ext
      · simp [position, Axes.second]
      · simp [position, Axes.second]
        norm_num,
      show time Axes.second = 1/4 by simp [time, Axes.second]; norm_num, norm_real]
    norm_num)
  have h₃ := ray_scale S h (q := Axes.third) S.future_third (by
    rw [show position Axes.third = ((-1/4:ℝ):ℂ) + ((-1/4:ℝ):ℂ) * I by
      apply Complex.ext
      · simp [position, Axes.third]
      · simp [position, Axes.third]
        norm_num,
      show time Axes.third = 1/2 by simp [time, Axes.third]; norm_num]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, norm_I]
    norm_num)
  obtain ⟨a,b,c,rfl⟩ := Axes.onto p
  simp only [Axes.point, smul_add, T.add, mul_apply_eq_comp]
  rw [h₁, h₂, h₃]

/-- Points near a given point in a double cone. -/
theorem exists_core {O : Set Point} (hO : IsOpen O) (hp : p ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ (fun q => q + p) '' core ρ ⊆ O := by
  obtain ⟨ρ,hρ,hb⟩ := Metric.isOpen_iff.mp hO p hp
  refine ⟨ρ, hρ, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  apply hb
  obtain ⟨h₁,h₂,h₃⟩ := core_bound hq
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq,
    Real.dist_eq, Real.dist_eq]
  simpa using And.intro h₁ ⟨h₂,h₃⟩

namespace Speed

variable (h : Speed G T) (S : Space G T R)

include h S

/-- The algebra of a shifted future cone. -/
private theorem tip_image (r a : ℝ) :
    conjugate (dilation h.future r) (G.net.alg ((fun p => p + a • unit) '' Dilation.forward)) =
      G.net.alg ((fun p => p + (Real.exp r * a) • unit) '' Dilation.forward) := by
  rw [← translate_eq S.covariant, ← translate_eq S.covariant, ← conjugate_mul]
  have he : dilation h.future r * translation T (a • unit) =
      translation T ((Real.exp r * a) • unit) * dilation h.future r := by
    apply LinearIsometryEquiv.ext
    intro x
    change dilation h.future r (T.op (a • unit) x) = T.op _ (dilation h.future r x)
    rw [dilation_translate S, smul_smul]
  rw [he, conjugate_mul]
  congr 1
  exact automorphism h.future.1 h.future.2 r

/-- A short dilation of a centered double cone. -/
private theorem core_image (hρ : 0 < ρ) (hr : |r| ≤ 1/1000) :
    conjugate (dilation h.future r) (G.net.alg (core ρ)) ≤ G.net.alg (core (4*ρ)) := by
  let tip (a : ℝ) : Set Point := (fun p => p + (-a) • unit) '' Dilation.forward
  have hc {a b : ℝ} (hab : a ≤ b) : core a ⊆ tip b := by
    intro p hp
    exact ⟨p + b • unit, core_forward hab ⟨p,hp,rfl⟩, by simp⟩
  have hm {a b : ℝ} (hab : a ≤ b) : tip a ⊆ tip b := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨p + (b-a) • unit, forward_shift (by linarith) ⟨p,hp,rfl⟩, ?_⟩
    change p + (b-a) • unit + (-b) • unit = p + (-a) • unit
    module
  have hs : StandardAt (G.net.alg (tip (5*ρ))) G.vacuum :=
    h.future.transport (u := translation T ((-(5*ρ)) • unit)) (S.fixed _)
      (translate_eq S.covariant _ _)
  have he : Real.exp r ≤ 5 := by
    have h₁ : r ≤ 1 := (le_abs_self r).trans (hr.trans (by norm_num))
    exact (Real.exp_le_exp.mpr h₁).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hv : (dilation h.future r).symm G.vacuum = G.vacuum := by
    apply (dilation h.future r).injective
    rw [LinearIsometryEquiv.apply_symm_apply, dilation_vacuum]
  intro Z hZ
  have hX := mem_conjugate.mp hZ
  let X := (dilation h.future r).conjStarAlgEquiv.symm Z
  have hZX : Z = (dilation h.future r).conjStarAlgEquiv X :=
    ((dilation h.future r).conjStarAlgEquiv.apply_symm_apply Z).symm
  refine Pair.algebra (M := G.net.alg (tip (5*ρ))) (G.net.mono (hc (by linarith))) hs.2 ?_ ?_
  · have h₁ := conjugate_mono (dilation h.future r) (G.net.mono (hc (le_refl ρ))) hZ
    have h₂ := h.tip_image S r (-ρ)
    rw [h₂] at h₁
    refine G.net.mono ?_ h₁
    have h₃ := hm (a := Real.exp r * ρ) (b := 5*ρ) (mul_le_mul_of_nonneg_right he hρ.le)
    simpa only [tip, mul_neg] using h₃
  · have hg := h.graph_move S hρ (subset_closure ⟨X, hX, rfl⟩ :
      (X G.vacuum, star X G.vacuum) ∈ Pair.graph _ G.vacuum) hr
    have hst : star Z = (dilation h.future r).conjStarAlgEquiv (star X) := by
      rw [hZX]
      exact ((dilation h.future r).conjStarAlgEquiv.map_star' X).symm
    rw [hst, hZX]
    change (dilation h.future r (X ((dilation h.future r).symm G.vacuum)),
      dilation h.future r (star X ((dilation h.future r).symm G.vacuum))) ∈ _
    rw [hv]
    exact hg

/-- Both statements for all open regions at one time. -/
private theorem image_short (hr : |r| ≤ 1/1000) (O : Set Point) (hO : IsOpen O) :
    conjugate (dilation h.future r) (G.net.alg O) ≤
      G.net.alg ((fun p => Real.exp r • p) '' O) := by
  have hopen : IsOpen ((fun p : Point => Real.exp r • p) '' O) :=
    (Homeomorph.smulOfNeZero (Real.exp r) (Real.exp_ne_zero r)).isOpenMap O hO
  rw [conjugate_le]
  refine G.net.generate O _ hO fun p hp => ?_
  obtain ⟨a, ha, hsub⟩ := exists_core hO hp
  obtain ⟨b, hb, hsub'⟩ := exists_core hopen (mem_image_of_mem _ hp)
  let ρ := min a (b/4)
  have hρ : 0 < ρ := lt_min ha (by linarith)
  refine ⟨(fun q => q + p) '' core ρ, (Homeomorph.addRight p).isOpenMap _ (core_open ρ),
    ⟨0, ?_, zero_add p⟩, ?_⟩
  · change ‖position 0‖ + |time 0| < ρ
    rw [show position 0 = 0 by apply Complex.ext <;> simp [position], show time 0 = 0 by simp [time]]
    simpa using hρ
  rw [← conjugate_le, ← translate_eq S.covariant, ← conjugate_mul]
  have he : dilation h.future r * translation T p =
      translation T (Real.exp r • p) * dilation h.future r := by
    apply LinearIsometryEquiv.ext
    exact dilation_translate S h.future r p
  rw [he, conjugate_mul]
  refine (conjugate_mono _ (h.core_image S hρ hr)).trans ?_
  rw [translate_eq S.covariant]
  refine G.net.mono ((image_mono (core_mono ?_)).trans hsub')
  linarith [min_le_right a (b/4)]

private theorem image_le (r : ℝ) (O : Set Point) (hO : IsOpen O) :
    conjugate (dilation h.future r) (G.net.alg O) ≤
      G.net.alg ((fun p => Real.exp r • p) '' O) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1000*|r|)
  have hpos : (0:ℝ) < k+1 := by positivity
  have ha : |r/(k+1)| ≤ 1/1000 := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    linarith
  have hn (n : ℕ) (O : Set Point) (hO : IsOpen O) :
      conjugate (dilation h.future (n*(r/(k+1)))) (G.net.alg O) ≤
        G.net.alg ((fun p => Real.exp (n*(r/(k+1))) • p) '' O) := by
    induction n generalizing O with
    | zero =>
      have h₀ : dilation h.future ((0:ℕ)*(r/(k+1))) = 1 := by
        apply LinearIsometryEquiv.ext
        intro x
        rw [Nat.cast_zero, zero_mul]
        exact motion_zero _ x
      rw [h₀, conjugate_one]
      simp
    | succ n ih =>
      have hs : dilation h.future ((n+1:ℕ)*(r/(k+1))) =
          dilation h.future (r/(k+1)) * dilation h.future (n*(r/(k+1))) := by
        apply LinearIsometryEquiv.ext
        intro x
        rw [Nat.cast_succ, add_mul, one_mul, add_comm]
        exact motion_add _ _ _ x
      have hopen : IsOpen ((fun p : Point => Real.exp (n*(r/(k+1))) • p) '' O) :=
        (Homeomorph.smulOfNeZero _ (Real.exp_ne_zero _)).isOpenMap O hO
      rw [hs, conjugate_mul]
      refine ((conjugate_mono _ (ih O hO)).trans (h.image_short S ha _ hopen)).trans_eq ?_
      rw [image_image]
      congr 2
      funext p
      rw [smul_smul, ← Real.exp_add, Nat.cast_succ, add_mul, one_mul, add_comm]
  have hf := hn (k+1) O hO
  rwa [Nat.cast_succ, mul_div_cancel₀ _ hpos.ne'] at hf

/-- The modular group of the future cone is a dilation of the net. -/
theorem dilates : Dilates G T (dilation h.future) where
  vacuum := dilation_vacuum h.future
  add r s := by
    apply LinearIsometryEquiv.ext
    exact motion_add _ r s
  strong x := motion_continuous _ x
  image r O hO := by
    refine le_antisymm (h.image_le S r O hO) ?_
    have hopen : IsOpen ((fun p : Point => Real.exp r • p) '' O) :=
      (Homeomorph.smulOfNeZero _ (Real.exp_ne_zero _)).isOpenMap O hO
    have hh := h.image_le S (-r) _ hopen
    have hi : dilation h.future (-r) = (dilation h.future r)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left (LinearIsometryEquiv.ext fun x => ?_)
      change motion _ (-r) (motion _ r x) = x
      rw [← motion_add, neg_add_cancel, motion_zero]
    rw [hi, image_image] at hh
    have he : (fun p : Point => Real.exp (-r) • Real.exp r • p) '' O = O := by
      simp only [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, image_id']
    rw [he, conjugate_le, inv_inv] at hh
    exact hh
  translate r p x := dilation_translate S h.future r p x

end Speed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
