module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Power
public import UniqueCFT.Conformal.Sector.Four
public import UniqueCFT.Analysis.Modular.Complement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The modular readings of two opposite wedges on a heated local vector.
Moving the null origin of a wedge adds the energy along that null direction.
The base readings of opposite wedges cancel, so the sum is the energy in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Sector UniqueCFT.Entropy.Sector
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation)
open Complex Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ t : ℝ} {x : E} {p : Point}
    {M : VonNeumannAlgebra E}

/-- Complementary algebras have opposite readings. -/
theorem value_complement {Ω : E} (h : Regular Ω x M) (k : Regular Ω x M.commutant) :
    value Ω x M + value Ω x M.commutant = 0 := by
  have he (t : ℝ) : boostAt Ω M.commutant (Real.exp t) x = boostAt Ω M (Real.exp (-t)) x := by
    rw [boostAt_eq k.standardAt, boostAt_eq h.standardAt, Real.log_exp, Real.log_exp,
      standard_commutant h.standardAt.1 h.standardAt.2 k.standardAt.2]
    exact motion_complement _ _ _
  have hd := k.derivative
  simp only [he] at hd
  have ha : HasDerivAt (fun t => ⟪x,boostAt Ω M (Real.exp t) x⟫_ℂ)
      (I * (value Ω x M : ℂ)) (-(0:ℝ)) := by simpa only [neg_zero] using h.derivative
  have hc := ha.scomp (h := fun t => -t) 0 (hasDerivAt_id' 0).neg
  have hi := congrArg Complex.im (hd.unique hc)
  simp only [neg_smul, one_smul, neg_im, I_mul_im, ofReal_re] at hi
  linarith only [hi]

private theorem slope (hx : x ∈ (along T p).generatorDomain) (κ c : ℝ) :
    Tendsto (fun s : ℝ => (⟪x, T.op (((Real.exp (-(κ*s))-1)*c) • p) x⟫_ℂ).im / s)
      (𝓝[>] 0) (𝓝 (-(κ*c) * power T p x)) := by
  have ht : HasDerivAt (fun s : ℝ => (Real.exp (-(κ*s))-1)*c) (-(κ*c)) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul κ).neg.exp).sub_const 1).mul_const c
  have hd : HasDerivAt (fun s : ℝ => (⟪x, T.op (s • p) x⟫_ℂ).im) (power T p x)
      ((Real.exp (-(κ*0))-1)*c) := by simpa using power_derivative hx
  have h := (hd.scomp 0 ht).tendsto_slope_zero_right
  have h₀ : (⟪x,x⟫_ℂ).im = 0 := by simp [inner_self_eq_norm_sq_to_K, sq]
  simpa only [Function.comp_apply, zero_add, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_mul,
    zero_smul, T.zero, one_apply_eq_self, h₀, sub_zero, smul_eq_mul, div_eq_inv_mul] using h

/-- A translated algebra adds the energy of the direction, with the boost weight κ. -/
private theorem translated (hv : ∀ q, T.op q G.vacuum = G.vacuum) {κ : ℝ}
    (hB : ∀ s c y, boostAt G.vacuum M (Real.exp s) (T.op (c • p) y) =
      T.op ((Real.exp (κ*s)*c) • p) (boostAt G.vacuum M (Real.exp s) y))
    (h : Regular G.vacuum x M) {c : ℝ}
    (k : Regular G.vacuum x (conjugate (translation T (c • p)) M))
    (hx : x ∈ (along T p).generatorDomain) :
    value G.vacuum x (conjugate (translation T (c • p)) M) - value G.vacuum x M =
      -(κ*c) * power T p x := by
  apply tendsto_nhds_unique_of_eventuallyEq (h.pair k) (slope hx κ c)
  refine Eventually.of_forall fun s => ?_
  let B := boostAt G.vacuum M (Real.exp s)
  have he : boostAt G.vacuum (conjugate (translation T (c • p)) M) (Real.exp s) x =
      B (T.op (((Real.exp (-(κ*s))-1)*c) • p) x) := by
    have hs := (canonical G.vacuum).covariant M (translation T (c • p)) (hv _) _ (Real.exp_pos s)
    change boostAt G.vacuum (conjugate (translation T (c • p)) M) (Real.exp s) =
      translation T (c • p) * B * (translation T (c • p))⁻¹ at hs
    rw [hs, hB]
    change T.op (c • p) (B (T.op (-(c • p)) x)) = _
    rw [← neg_smul, hB, ← mul_apply_eq_comp, ← T.add, ← add_smul]
    congr 3
    have h₁ : Real.exp (κ*s) * Real.exp (-(κ*s)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination -c * h₁
  dsimp only
  rw [he, B.inner_map_map]

namespace Space

variable (S : Space G T R) (K : Kinematics G)

include S

/-- The reading of the ordinary wedge with first null origin at time t. -/
theorem wedge_value (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (t : ℝ) :
    value G.vacuum x (G.net.alg (wedge t 0 0)) =
      value G.vacuum x (G.net.cut 0) + t * power T (rotate Real.pi (0,0,1)) x := by
  have hr : rotate Real.pi (0,0,1) = (-1,0,0) := by
    simp only [rotate_apply, ofSpaceTime, Real.cos_pi, Real.sin_pi]
    ext <;> norm_num
  have hd : x ∈ (along T (-1,0,0)).generatorDomain := by
    obtain ⟨A,_,rfl⟩ := hx
    rw [← hr]
    exact S.heat_null Real.pi hτ.1 _
  have hN : conjugate (translation T (t • (-1,0,0))) (G.net.cut 0) = G.net.alg (wedge t 0 0) := by
    have hb := S.shift.base t
    rwa [show S.shift.op t = translation T (t • (-1,0,0)) by
      change translation T (-t,0,0) = _
      congr 1
      ext <;> simp] at hb
  have h₀ : Regular G.vacuum x (G.net.cut 0) := by
    have h := S.probe_wedge hτ hx 0
    rwa [show wedge 0 0 0 = region 0 by
      rw [wedge_zero, neg_zero]; exact (region_const 0).symm] at h
  have hv := translated (p := (-1,0,0)) S.fixed (κ := -1) (fun s c y => ?_) h₀ (c := t)
    (by rw [hN]; exact S.probe_wedge hτ hx t) hd
  · rw [hN] at hv
    rw [hr]
    linarith only [hv]
  · have h := (MagneticNet.Null.minus S.covariant S.fixed S.spectrum).1 _ (Real.exp_pos s) (-c) y
    rw [show c • ((-1,0,0) : Point) = (-c,0,0) by ext <;> simp, h]
    congr 2
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, neg_mul, one_mul, Real.exp_neg, div_eq_mul_inv]
      ring
    · simp
    · simp

include K

/-- The opposite wedge with the same diameter. -/
theorem opposite_value (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (t : ℝ) :
    Regular G.vacuum x (G.net.alg (wedge t 0 Real.pi)) ∧
    value G.vacuum x (G.net.alg (wedge t 0 Real.pi)) =
      -value G.vacuum x (G.net.cut 0) + t * power T (rotate 0 (0,0,1)) x := by
  have hr : rotate 0 (0,0,1) = (0,0,1) := by
    simp only [rotate_apply, ofSpaceTime, Real.cos_zero, Real.sin_zero]
    ext <;> norm_num
  have hd : x ∈ (along T (0,0,1)).generatorDomain := by
    obtain ⟨A,_,rfl⟩ := hx
    have h := S.heat_null 0 hτ.1 (A G.vacuum)
    rwa [hr] at h
  let V := translation T (t • (0,0,1))
  have hVv : V G.vacuum = G.vacuum := S.fixed _
  have h₀ : Regular G.vacuum x (G.net.cut 0) := by
    have h := S.probe_wedge hτ hx 0
    rwa [show wedge 0 0 0 = region 0 by
      rw [wedge_zero, neg_zero]; exact (region_const 0).symm] at h
  have hN : conjugate V (G.net.cut 0) = G.net.alg {p : Point | 0 < p.1 ∧ t < p.2.2} := by
    rw [Net.cut, UniqueCFT.Modular.Table.translate_eq S.covariant]
    congr 1
    rw [show region 0 = {p : Point | 0 < p.1 ∧ 0 < p.2.2} from region_const 0]
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨by simpa using hr.1, by simpa using hr.2⟩
    · intro hq
      refine ⟨q - (0,0,t), ⟨by simpa using hq.1, by simpa using hq.2⟩, ?_⟩
      ext <;> simp
  have hO : IsOpen {p : Point | 0 < p.1 ∧ t < p.2.2} := by
    have h₁ : Continuous fun p : Point => p.1 := by fun_prop
    have h₂ : Continuous fun p : Point => p.2.2 := by fun_prop
    exact (isOpen_lt continuous_const h₁).inter (isOpen_lt continuous_const h₂)
  have hs := G.base.transport hVv rfl
  have hfit : Fits T (G.net.alg (core ρ)) (conjugate V (G.net.cut 0)) := by
    rw [hN]
    refine S.fits (ρ+1,0,ρ+1+t) (fun p h₁ _ h₃ => ?_)
    rw [abs_lt] at h₁ h₃
    exact ⟨by linarith [h₁.1], by linarith [h₃.1]⟩
  have hdual : Fits T (G.net.alg (core ρ)) (conjugate V (G.net.cut 0)).commutant := by
    rw [hN]
    exact S.fits_dual (s := 0) (a := t) hO fun p hp => by simpa using hp
  have hk := S.probe_regular hτ hx hfit hdual hs
  have hc : Regular G.vacuum x (conjugate V (G.net.cut 0)).commutant :=
    S.probe_regular hτ hx hdual (by rwa [VonNeumannAlgebra.commutant_commutant])
      ⟨hs.2, by rw [VonNeumannAlgebra.commutant_commutant]; exact hs.1⟩
  have hw : (conjugate V (G.net.cut 0)).commutant = G.net.alg (wedge t 0 Real.pi) := by
    have hm : (mirror G.base).image (G.net.cut 0) = (G.net.cut 0).commutant :=
      conjugation_image G.base.1 G.base.2
    rw [conjugate_commutant, ← hm]
    change conjugate V ((mirror G.base).image (G.net.alg (region 0))) = _
    rw [K.mirror_image _ (isOpen_region 0), UniqueCFT.Modular.Table.translate_eq S.covariant]
    congr 1
    rw [show region 0 = {p : Point | 0 < p.1 ∧ 0 < p.2.2} from region_const 0]
    ext q
    have hq : q ∈ wedge t 0 Real.pi ↔ q.2.2 < t ∧ q.1 < 0 := by
      rw [wedge, mem_ofPred_eq, projection_pi, projection_add_pi, projection_pi]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁, by linarith⟩
    rw [hq]
    constructor
    · rintro ⟨r,⟨h₁,h₂⟩,rfl⟩
      simp only [reflect] at h₁ h₂
      exact ⟨by simp; linarith, by simpa using h₁⟩
    · intro h
      refine ⟨q - (0,0,t), ⟨by simpa [reflect] using h.2, by simpa [reflect] using h.1⟩, ?_⟩
      ext <;> simp
  have hv := translated (p := (0,0,1)) S.fixed (κ := 1) (fun s c y => ?_) h₀ (c := t) hk hd
  · rw [← hw]
    refine ⟨hc, ?_⟩
    have ha := value_complement hk hc
    rw [hr]
    linarith only [hv, ha]
  · have h := (MagneticNet.Null.plus S.covariant S.fixed S.spectrum).1 _ (Real.exp_pos s) c y
    rw [show c • ((0,0,1) : Point) = (0,0,c) by ext <;> simp, h, one_mul]
    congr 2
    ext <;> simp

/-- Opposite wedges of diameter t read t times the energy. -/
theorem wedge_pair_zero (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (t : ℝ) :
    value G.vacuum x (G.net.alg (wedge t 0 0)) +
      value G.vacuum x (G.net.alg (wedge t 0 Real.pi)) = t * power T unit x := by
  have hu := null_add 0
  rw [zero_add] at hu
  obtain ⟨A,_,he⟩ := id hx
  have hp := power_add (T := T) (x := x) (p := rotate 0 (0,0,1)) (q := rotate Real.pi (0,0,1))
    (by rw [he]; exact S.heat_null _ hτ.1 _) (by rw [he]; exact S.heat_null _ hτ.1 _)
    (by rw [hu, he]; exact S.heat_time hτ.1 _)
  rw [hu] at hp
  rw [S.wedge_value hτ hx, (S.opposite_value K hτ hx t).2, hp]
  ring

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
