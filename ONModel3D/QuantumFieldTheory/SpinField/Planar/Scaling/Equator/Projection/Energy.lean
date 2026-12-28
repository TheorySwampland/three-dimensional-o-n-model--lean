module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Norms of ordered words from single-insertion energy estimates

At word length `j` split an interval of exponential weights into
`j` equal parts. Each insertion loses one part and costs at most a
constant times `j^(σ d)`. Summing over the output bands and estimating
`j^j` by the exponential series gives subfactorial growth.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire

open Critical QFTInfra.WightmanAxiom Real Decay
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {P : Set RealTest}
    {W : JointDistribution 2 (Fin 2)} {a ρ s t C h σ d : ℝ}

/-- A resolution of the word vectors and of a single insertion
between bands. Only the stated convergence and the vacuum band are used. -/
structure Energy (J : JointField 2 E (Fin 2)) (P : Set RealTest) where
  slice : ℕ → E →L[ℂ] E
  block : Letter P → ℕ → ℕ → E →L[ℂ] E
  vacuum : ∀ m, slice m J.vacuum.val = if m = 0 then J.vacuum.val else 0
  resolve : ∀ u : List (Letter P), HasSum (fun m => slice m (vector J u)) (vector J u)
  insert : ∀ p u m, HasSum (fun n => block p m n (slice n (vector J u)))
    (slice m (vector J (p :: u)))

namespace Energy

variable (A : Energy J P) {F : Set (Letter P)}

def Control (σ d : ℝ) : Prop :=
  ∀ p, ∃ B > (0 : ℝ), ∀ m n k : ℕ,
    ‖A.block p m n‖ * (Nat.dist m n : ℝ)^k ≤
      B * (1+(m:ℝ)+n)^d * B^k * (k.factorial : ℝ)^σ

def Estimate (F : Set (Letter P)) (ρ s a C : ℝ) : Prop :=
  ∀ p ∈ F, ∀ m n,
    ‖A.block p m n‖ ≤ C * (1+(m:ℝ)+n)^(ρ*s) * exp (-(4*a) * level ρ (Nat.dist m n))

theorem Control.estimate {A : Energy J P} (he : A.Control σ d) (hσ : 1 < σ) (hf : F.Finite) :
    ∃ a C, 0 < a ∧ 0 < C ∧ A.Estimate F σ⁻¹ (σ*d) a C := by
  unfold Control at he
  choose B hB hbound using he
  obtain ⟨K,hK⟩ := (hf.image B).bddAbove
  let L := max 1 K
  have hL : 0 < L := one_pos.trans_le (le_max_left _ _)
  have hs : 0 < σ := lt_trans zero_lt_one hσ
  refine ⟨σ / (2 * L^σ⁻¹) / 4, 2^σ * L, by positivity, by positivity, ?_⟩
  intro p hp m n
  have hb : B p ≤ L := (hK (Set.mem_image_of_mem B hp)).trans (le_max_right _ _)
  have h₀ := hB p
  have hh := exponential hs hL (x := (Nat.dist m n : ℝ)) (y := ‖A.block p m n‖)
    (D := L * (1+(m:ℝ)+n)^d) (by positivity) (by positivity) (by positivity)
    fun k => (hbound p m n k).trans (by gcongr)
  rw [inv_mul_cancel_left₀ hs.ne', mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
    mul_assoc (2^σ) L]
  exact hh

private theorem entry (he : A.Estimate F ρ s a C) (hC : 0 < C)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hs : 0 ≤ s) (hs' : s < 1)
    (hh : 0 < h) (hh' : h ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 2*a)
    {p : Letter P} (hp : p ∈ F) (m n : ℕ) (u : E) {B : ℝ}
    (hu : exp ((t+h) * level ρ n) * ‖u‖ ≤ B) :
    ‖exp (t * level ρ m) • A.block p m n u‖ ≤
      C * (2/h)^s * exp a * B * kernel a ρ (Nat.dist m n) := by
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left ((A.block p m n).le_opNorm u) (exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (he p hp m n) (norm_nonneg u)) (exp_pos _).le).trans ?_
  have hb := transfer hr hr' hs hs'.le hh hh' ht ht' m n
  calc
    _ = C * (exp (t * level ρ m) * (1+(m:ℝ)+n)^(ρ*s) *
        exp (-(4*a) * level ρ (Nat.dist m n))) * ‖u‖ := by ring
    _ ≤ C * ((2/h)^s * exp a * exp ((t+h) * level ρ n) * kernel a ρ (Nat.dist m n)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) (norm_nonneg _)
    _ = C * (2/h)^s * exp a * (exp ((t+h) * level ρ n) * ‖u‖) *
        kernel a ρ (Nat.dist m n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
      (exp_pos _).le

private theorem weighted (he : A.Estimate F ρ s a C) (ha : 0 < a) (hC : 0 < C)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hs : 0 ≤ s) (hs' : s < 1)
    (hh : 0 < h) (hh' : h ≤ a) (hv : ‖J.vacuum.val‖ = 1)
    (u : List (Letter P)) (hu : ∀ p ∈ u, p ∈ F)
    (ht : 0 ≤ t) (ht' : t + u.length * h ≤ 2*a) (m : ℕ) :
    exp (t * level ρ m) * ‖A.slice m (vector J u)‖ ≤
      (C * (2/h)^s * exp a * mass a ρ)^u.length := by
  induction u generalizing m t with
  | nil =>
    change exp (t * level ρ m) * ‖A.slice m J.vacuum.val‖ ≤ _ ^ (0:ℕ)
    rw [A.vacuum]
    by_cases hm : m = 0
    · subst m
      simp [level, Real.zero_rpow hr.ne', hv]
    · simp [hm]
  | cons p u ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at ht'
    have h₀ : t ≤ 2*a := le_trans (le_add_of_nonneg_right (by positivity)) ht'
    have h₁ : (t+h) + u.length * h ≤ 2*a := by linarith
    have h₂ := ih (fun _ h => hu _ (List.mem_cons_of_mem _ h)) (add_nonneg ht hh.le) h₁
    have hm : 0 < mass a ρ := zero_lt_one.trans_le (mass_one _ _)
    have h₃ := norm_row ha hr m (by positivity :
        0 ≤ C * (2/h)^s * exp a * (C * (2/h)^s * exp a * mass a ρ)^u.length)
      ((A.insert p u m).const_smul (exp (t * level ρ m))) fun n =>
        A.entry he hC hr hr' hs hs' hh hh' ht h₀ (hu p List.mem_cons_self) m n _ (h₂ n)
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le] at h₃
    refine h₃.trans_eq ?_
    rw [List.length_cons, pow_succ]
    ring

theorem estimate_norm (he : A.Estimate F ρ s a C) (ha : 0 < a) (hC : 0 < C)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hs : 0 ≤ s) (hs' : s < 1)
    (hv : ‖J.vacuum.val‖ = 1) :
    ∃ B > (0:ℝ), ∀ u : List (Letter P), (∀ p ∈ u, p ∈ F) →
      ‖vector J u‖ ≤ B^u.length * (u.length.factorial : ℝ)^s := by
  let K := C * (2/a)^s * exp a * mass a ρ
  have hm : 1 ≤ mass a ρ := mass_one _ _
  have hm' := zero_lt_one.trans_le hm
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K * (exp 1)^s * mass a ρ, by positivity, fun u hu => ?_⟩
  by_cases hn : u.length = 0
  · have he : vector J u = J.vacuum.val :=
      (congrArg (vector J) (List.length_eq_zero_iff.mp hn)).trans rfl
    simp [hn, he, hv]
  let j := u.length
  have hj : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hj' := zero_lt_one.trans_le hj
  have hh : a / j ≤ a := div_le_self ha.le hj
  have hb := A.weighted he ha hC hr hr' hs hs' (div_pos ha hj') hh hv u hu ha.le
    (show a + j * (a / j) ≤ 2*a by rw [mul_div_cancel₀ _ hj'.ne', two_mul])
  have heq : C * (2/(a/j))^s * exp a * mass a ρ = K * (j:ℝ)^s := by
    rw [show 2 / (a / j) = (2/a) * j by field_simp, Real.mul_rpow (by positivity)
      (by positivity)]
    unfold K
    ring
  rw [heq] at hb
  have hsum := norm_row ha hr 0 (pow_nonneg (by positivity : 0 ≤ K * (j:ℝ)^s) j)
    (A.resolve u) (fun m => by
      rw [Nat.dist_zero_left, kernel, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ (exp_pos _), mul_comm]
      exact hb m)
  have hf : (j:ℝ)^j ≤ exp 1 ^ j * (j.factorial : ℝ) := by
    rw [← div_le_iff₀ (by positivity), ← Real.exp_mul_natCast, one_mul]
    exact Real.pow_div_factorial_le_exp _ (by positivity) j
  have hfac := Real.rpow_le_rpow (by positivity) hf hs
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hj'.le,
    mul_comm (j:ℝ) s, Real.rpow_mul_natCast hj'.le, ← Real.rpow_natCast_mul
      (Real.exp_pos 1).le, mul_comm (j:ℝ) s, Real.rpow_mul_natCast (Real.exp_pos 1).le] at hfac
  refine hsum.trans ?_
  rw [mul_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hfac (pow_nonneg hK.le _))
    (le_self_pow₀ hm hn) hm'.le (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow]
  ring

theorem Control.growth {A : Energy J P} (he : A.Control σ d)
    (hσ : 1 < σ) (hd : 0 ≤ d) (hs : σ*d < 1)
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W) :
    Growth W P := by
  intro F hf
  obtain ⟨a,C,ha,hC,hb⟩ := he.estimate hσ hf
  have h₀ : 0 < σ := zero_lt_one.trans hσ
  obtain ⟨B,hB,hbound⟩ := A.estimate_norm hb ha hC (inv_pos.mpr h₀)
    (inv_le_one_of_one_le₀ hσ.le) (mul_nonneg h₀.le hd) hs hr.unit
  refine ⟨B, σ*d, hB, mul_nonneg h₀.le hd, hs, fun u hu => ?_⟩
  rw [Reeh.pairing_vector hr had hw]
  have hh := hbound u hu
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)] at hh
  exact hh

end Energy
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire
end

/-!
## Time derivative estimates on unit energy bands

The factor `2^(k-j)` allows each endpoint of a band to contribute
one time derivative. The binomial sum preserves the Gevrey order.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy

open Critical QFTInfra.WightmanAxiom MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {σ d : ℝ}

def cost (f : RealTest) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (∫ x, ‖Gevrey.timeJet j f x‖) * 2^(k-j) * k.choose j

theorem cost_le (hσ : 0 ≤ σ) {f : RealTest} (hf : f ∈ Gevrey.windows σ) :
    ∃ B > (0 : ℝ), ∀ k, cost f k ≤ B * (B+2)^k * (k.factorial : ℝ)^σ := by
  obtain ⟨B,hB,hf⟩ := hf.2
  refine ⟨B,hB,fun k => ?_⟩
  rw [cost, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have he : (j.factorial : ℝ)^σ ≤ (k.factorial : ℝ)^σ :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.factorial_le
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) hσ
  have h := (hf j).trans (mul_le_mul_of_nonneg_left he (pow_nonneg hB.le _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (show 0 ≤ (2:ℝ)^(k-j) by positivity)) (Nat.cast_nonneg (k.choose j))).trans_eq ?_
  rw [pow_succ]
  ring

/-- An estimate at a single insertion, before optimizing the number
of integrations by parts. -/
def Derivatives (A : Energy J (Gevrey.windows σ)) (d : ℝ) : Prop :=
  ∀ p, ∃ D > (0 : ℝ), ∀ m n k : ℕ,
    ‖A.block p m n‖ * (Nat.dist m n : ℝ)^k ≤
      D * (1+(m:ℝ)+n)^d * cost p.2.val k

theorem Derivatives.control {A : Energy J (Gevrey.windows σ)}
    (h : A.Derivatives d) (hσ : 0 ≤ σ) : A.Control σ d := by
  intro p
  obtain ⟨D,hD,hd⟩ := h p
  obtain ⟨B,hB,hb⟩ := cost_le hσ p.2.property
  let K := max (D*B) (B+2)
  have h₀ : D*B ≤ K := le_max_left _ _
  have h₁ : B+2 ≤ K := le_max_right _ _
  have hk := (mul_pos hD hB).trans_le h₀
  refine ⟨K,hk,fun m n k => ?_⟩
  refine (hd m n k).trans ((mul_le_mul_of_nonneg_left (hb k) (by positivity :
    0 ≤ D * (1+(m:ℝ)+n)^d)).trans ?_)
  calc
    _ = D*B * (1+(m:ℝ)+n)^d * (B+2)^k * (k.factorial : ℝ)^σ := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy
end

/-! ## Scale and conformal identities at the calibrated law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open MeasureTheory NonGaussian Inversion Orbit
open Rigid (Calibrated line)
open ConformalFieldTheory.Ward (RealTime)
open scoped Topology

theorem Comparison.fixed_of_energy {μ : FieldLaw 2} {B : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {Δ σ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {D₀ : Set (Point 2)} {a : Point 2}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {A : Entire.Energy J (Gevrey.windows σ)}
    (h : Comparison W Δ (line μ 1) region D₀)
    (hm : Reconstructs μ B W) (hu : Calibrated μ Δ) (ha : 0 < line μ 1)
    (hΔ : 0 ≤ Δ) (h₀ : D₀ ∈ 𝓝 a) (hsub : D₀ ⊆ region)
    (hσ : 1 < σ) (hs : σ * Δ < 1)
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (he : A.Derivatives Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) :
    (∀ n l, RealTime Δ (W n l)) ∧ Scales μ Δ ∧ Law.dimension p μ = Δ ∧
      (∀ t, timeAct p t μ = μ) ∧ Conformal (Magnetic.kernel μ) Δ := by
  have hd : Δ < 1 := (le_mul_of_one_le_left hΔ hσ.le).trans_lt hs
  have hg := (he.control (zero_le_one.trans hσ.le)).growth hσ hΔ hs hr had hw
  exact h.fixed_of_gevrey hm hu ha hΔ hd h₀ hsub hσ hg hν hS hp hμ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
