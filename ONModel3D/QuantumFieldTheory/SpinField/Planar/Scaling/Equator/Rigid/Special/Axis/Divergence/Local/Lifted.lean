module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Hull
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Approximants near the hull of the Euclidean products are killed in the limit
by a real map which kills the smeared self-adjoint local vectors. The two
members of a pair may be turned by a phase and its conjugate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Probe (Clock chain increments)
open Complex Filter Set
open scoped Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {S : ℕ → E →L[ℂ] E} {a : ℕ → ℝ} {A : ℝ}

omit [CompleteSpace E] in
theorem chain_scale {k : ℕ} (z : Fin k → ℂ) (B : Fin k → E →L[ℂ] E) (c : Fin k → ℂ) :
    chain C Ω k z (fun i => c i • B i) = (∏ i, c i) • chain C Ω k z B := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    have h := ih (fun i => z i.succ) (fun i => B i.succ) (fun i => c i.succ)
    change C (z 0) ((c 0 • B 0) (chain C Ω k (fun i => z i.succ) fun i => c i.succ • B i.succ)) =
      _ • C (z 0) (B 0 (chain C Ω k (fun i => z i.succ) fun i => B i.succ))
    rw [h,smul_apply,map_smul,map_smul,map_smul,smul_smul,Fin.prod_univ_succ]

/-- The products are stable under a phase on the first member and its
conjugate on the second. -/
theorem products_turn (h : Clock C Ω) {T : Set (E →L[ℂ] E)} (h₁ : 1 ∈ T) (hT : ∀ (c : ℂ), ∀ B ∈ T, c • B ∈ T)
    {b : ℝ} (hb : 0 < b) {c : ℂ} (hc : ‖c‖ ≤ 1) {v : E × E} (hv : v ∈ products C Ω T b) :
    (c • v.1,conj c • v.2) ∈ products C Ω T b := by
  obtain ⟨k,B,s,hB,hs,hs',rfl⟩ := hv
  cases k with
  | zero =>
    have hi (r : ℝ) (i : Fin 1) : increments (fun _ => r) i = r := by
      rw [Subsingleton.elim i 0,Probe.increments_zero]
    refine ⟨1,fun _ => c • 1,fun _ => b,fun _ => ⟨?_,hT c _ h₁⟩,fun i => (hi b i).symm ▸ hb,
      fun i => (hi (2*b-b) i).symm ▸ (by linarith only [hb]),?_⟩
    · rw [norm_smul]
      exact (mul_le_mul hc ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · have hz (r : ℝ) (hr : 0 ≤ r) : C (I*(r:ℂ)) Ω = Ω := h.fixed (by simpa using hr)
      refine Prod.ext ?_ ?_
      · change c • Ω = C (I*((increments (fun _ : Fin 1 => b) 0 : ℝ):ℂ)) ((c • (1 : E →L[ℂ] E)) Ω)
        rw [hi,smul_apply,map_smul]
        exact congrArg (c • ·) (hz b hb.le).symm
      · change conj c • Ω = C (I*((increments (fun _ : Fin 1 => 2*b-b) 0 : ℝ):ℂ)) (star (c • (1 : E →L[ℂ] E)) Ω)
        rw [hi,star_smul,star_one,smul_apply,map_smul]
        exact congrArg (conj c • ·) (hz (2*b-b) (by linarith only [hb])).symm
  | succ k =>
    let d : Fin (k+1) → ℂ := Fin.cons c fun _ => 1
    have hd : ∏ i, d i = c := by simp [d,Fin.prod_univ_succ]
    have hd' : ∏ i : Fin (k+1), conj (d i.rev) = conj c := by
      rw [← hd,map_prod]
      exact Equiv.prod_comp Fin.revPerm fun i => conj (d i)
    refine ⟨k+1,fun i => d i • B i,s,fun i => ⟨?_,hT _ _ (hB i).2⟩,hs,hs',Prod.ext ?_ ?_⟩
    · rw [norm_smul]
      refine (mul_le_mul ?_ (hB i).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      cases i using Fin.cases with
      | zero => exact hc
      | succ i => simp [d]
    · change c • ray C Ω B s I = ray C Ω (fun i => d i • B i) s I
      rw [ray,ray,chain_scale,hd]
    · change conj c • ray C Ω (fun i => star (B i.rev)) (fun i => 2*b - s i.rev) I =
        ray C Ω (fun i => star (d i.rev • B i.rev)) (fun i => 2*b - s i.rev) I
      simp only [star_smul]
      rw [ray,ray]
      exact ((chain_scale _ _ fun i => conj (d i.rev)).trans (by rw [hd'])).symm

omit [CompleteSpace E] in
theorem Dominated.turn {g : Set (E × E)} {c : ℂ} (hg : ∀ v ∈ g, (c • v.1,conj c • v.2) ∈ g) {K : ℝ}
    {x : E × E} (hx : Dominated g K x) : Dominated g K (c • x.1,conj c • x.2) := by
  intro l m hl
  let L : E × E →L[ℝ] E × E := ((c • ContinuousLinearMap.fst ℂ E E).prod
    (conj c • ContinuousLinearMap.snd ℂ E E)).restrictScalars ℝ
  exact hx (l.comp L) m fun v hv => hl _ (hg v hv)

variable {ι : Type*} {l : Filter ι} {b K r : ι → ℝ} {x : ι → E × E} {w : ι → E}

omit [CompleteSpace E] in
theorem lift_bound (hS : Smear C S a) (hA : 0 ≤ A) (ha : Gevrey a A) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x : E, ‖lift S (order b) b x‖ ≤ B * ‖x‖ := by
  obtain ⟨B,hB,h⟩ := polynomial_bound hA ha 0
  refine ⟨B,hB,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with b hb hpos x
  have hpos' : 0 ≤ b := le_of_lt hpos
  rw [lift_apply]
  refine (hS.expand_bound (order b+1) (I*b) x).trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ hb) (norm_nonneg x))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg hpos',add_zero]

/-- The lifts of approximants near the hull vanish under the real map. -/
theorem lifted_vanish (hS : Smear C S a) (h : Clock C Ω) (hA : 0 ≤ A) (ha : Gevrey a A) {τ : ℝ} (hτ : 0 < τ)
    (hb : Tendsto b l (𝓝[>] 0)) {T : Set (E →L[ℂ] E)} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (Φ : E →L[ℝ] F) (hΦ : ∀ x, ‖Φ x‖ ≤ ‖x‖)
    (hz : ∀ (k : ℕ) (B : Fin k → E →L[ℂ] E) (u : Fin k → ℝ) (c : ℂ), (∀ i, B i ∈ T) →
      (∀ i, |u i| ≤ τ) → Φ (S 0 ((c • placed C B u) Ω + star (c • placed C B u) Ω)) = 0)
    (hx : ∀ᶠ i in l, ∃ y, Dominated (products C Ω T (b i)) (K i) y ∧ ‖x i - y‖ ≤ r i) (hK : ∀ᶠ i in l, 0 ≤ K i)
    (hKr : Tendsto (fun i => K i * Real.exp (-((b i)^(-(1/3:ℝ))))) l (𝓝 0)) (hr : Tendsto r l (𝓝 0))
    {q : ι → ℝ} (hq : Tendsto q l (𝓝 0)) (hw : ∀ᶠ i in l, ‖(x i).1 - w i‖ ≤ q i ∧ ‖(x i).2 - w i‖ ≤ q i) :
    Tendsto (fun i => Φ (lift S (order (b i)) (b i) (w i))) l (𝓝 0) := by
  obtain ⟨B,hB,hlift⟩ := lift_bound hS hA ha
  have hlim : Tendsto (fun i => 4 * Real.exp 1 * A * (K i * Real.exp (-((b i)^(-(1/3:ℝ))))) +
      2*B*(r i) + 2*B*(q i)) l (𝓝 0) := by
    have := ((hKr.const_mul (4 * Real.exp 1 * A)).add (hr.const_mul (2*B))).add (hq.const_mul (2*B))
    simpa only [mul_zero,add_zero] using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hx,hK,hw,hb.eventually hlift,hb.eventually (error_rate hA hτ ha),hb.eventually self_mem_nhdsWithin]
    with i ⟨y,hy,hyr⟩ hKi ⟨hw₁,hw₂⟩ hl he hpos
  let D := lift S (order (b i)) (b i)
  have h₁ : ‖Φ (D y.1 + D y.2)‖ ≤ K i * (4 * Real.exp 1 * A * Real.exp (-((b i)^(-(1/3:ℝ))))) :=
    (pair_estimate h hS hpos hτ Φ hΦ hz hy _).trans (mul_le_mul_of_nonneg_left he hKi)
  have h₂ : ‖D ((x i).1 - y.1)‖ ≤ B * r i := (hl _).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le (x i - y)).trans hyr) hB)
  have h₃ : ‖D ((x i).2 - y.2)‖ ≤ B * r i := (hl _).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le (x i - y)).trans hyr) hB)
  have h₄ : ‖D ((x i).1 - w i)‖ ≤ B * q i := (hl _).trans (mul_le_mul_of_nonneg_left hw₁ hB)
  have h₅ : ‖D ((x i).2 - w i)‖ ≤ B * q i := (hl _).trans (mul_le_mul_of_nonneg_left hw₂ hB)
  have h₆ : (2:ℝ) • Φ (D (w i)) = Φ (D y.1 + D y.2) + Φ (D ((x i).1 - y.1)) + Φ (D ((x i).2 - y.2)) -
      Φ (D ((x i).1 - w i)) - Φ (D ((x i).2 - w i)) := by
    rw [two_smul]
    simp only [map_add,map_sub]
    abel
  have h₇ : ‖(2:ℝ) • Φ (D (w i))‖ ≤ K i * (4 * Real.exp 1 * A * Real.exp (-((b i)^(-(1/3:ℝ))))) +
      B * r i + B * r i + B * q i + B * q i := by
    rw [h₆]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ ((hΦ _).trans h₂))) ((hΦ _).trans h₃)))
        ((hΦ _).trans h₄))) ((hΦ _).trans h₅))
  rw [norm_smul,Real.norm_two] at h₇
  change ‖Φ (D (w i))‖ ≤ _
  linarith only [h₇,norm_nonneg (Φ (D (w i)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
