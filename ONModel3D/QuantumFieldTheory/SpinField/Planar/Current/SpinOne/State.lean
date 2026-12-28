module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Local

/-!
# The radial state of an antisymmetric magnetic pair

Two different real components sit at the ends of a diameter. Exchanging
the ends changes the sign. The Gram kernel at two widths depends only on
their product and is read from the separated fourth moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Stress.Insertion
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open Stress.Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Stress.Shear (endpoints endpoints_good endpoints_smooth endpoints_fixed Direction)
open Stress.Shear.Angle (Regular Isotropic)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r s z : ℝ} {m n : ℕ}
    {x y : Point 2}

/-- The two orders of the two real components. -/
def labels : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]

/-- The sign of each order. -/
def sign : Fin 2 → ℝ := ![1, -1]

/-- A radial state is independent of the order in which its word is listed. -/
theorem state_comp (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Good x) (π : Equiv.Perm (Fin n)) :
    state G Δ (l ∘ π) (x ∘ π) = state G Δ l x := by
  have hp : Good (x ∘ π) :=
    ⟨hx.1.comp π.injective, fun i => hx.2.1 (π i), fun i => hx.2.2 (π i)⟩
  have he {m : ℕ} (r : Fin m → Fin 2) {y : Config 2 m} (hy : Good y) :
      ⟪state G Δ (l ∘ π) (x ∘ π), state G Δ r y⟫ = ⟪state G Δ l x, state G Δ r y⟫ := by
    rw [inner_state hc _ hp r hy, inner_state hc l hx r hy]
    let e : Fin (n + m) ≃ Fin (n + m) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr π (Equiv.refl _)).trans finSumFinEquiv)
    have ha {α : Type} (f : Fin n → α) (g : Fin m → α) :
        Fin.append (f ∘ π) g = Fin.append f g ∘ e := by
      funext i
      cases i using Fin.addCases <;> simp [e]
    have hs : (hp.word (l ∘ π)).scale Δ = (hx.word l).scale Δ :=
      Equiv.prod_comp π fun i => radius (x i) ^ (2 * Δ)
    have hg := Radial.reindex hc (Fin.append l r) ((hx.word l).joint_distinct (hy.word r)) e
    unfold Radial.pairing
    rw [hs]
    congr 1
    refine Eq.trans ?_ hg
    exact congrArg₂ (spin G (n + m)) (ha l r) (ha (hx.word l).outer y)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_left, inner_sub_left,
    he _ hp, he _ hx, sub_self, sub_self, sub_self]

/-- The scale factor cancels the radial weight of the two legs. -/
def shell (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) (x : Point 2) : Space G Δ :=
  ∑ i : Fin 2, (sign i * r ^ (2 * Δ)) • state G Δ (labels i) (endpoints r x)

theorem shell_smooth (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (shell G Δ)) (r, x) := by
  unfold Function.uncurry shell
  refine ContDiffAt.sum fun i _ => ?_
  have hp : ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => sign i * p.1 ^ (2 * Δ)) (r, x) :=
    contDiffAt_const.mul (contDiffAt_fst.rpow_const_of_ne hr.ne')
  have hs : ContDiffAt ℝ ∞ (state G Δ (labels i)) (Function.uncurry endpoints (r, x)) :=
    state_smooth hc (labels i) (endpoints_good hr hr' x hx)
  have hq := hs.comp (r, x) (f := Function.uncurry endpoints) endpoints_smooth.contDiffAt
  exact hp.smul hq

theorem shell_regular (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) : Regular (shell G Δ r) := by
  intro x hx
  exact (shell_smooth hc hr hr' x hx).comp x
    (contDiffAt_const.prodMk (contDiffAt_id (𝕜 := ℝ)))

theorem endpoints_neg (r : ℝ) (x : Point 2) :
    endpoints r (-x) = endpoints r x ∘ Equiv.swap (0 : Fin 2) 1 := by
  funext i
  fin_cases i <;> simp [endpoints]

theorem shell_odd (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) : Odd (shell G Δ r) := by
  intro x hx
  have hg := endpoints_good hr hr' x hx
  have h₀ : labels 0 = labels 1 ∘ Equiv.swap (0 : Fin 2) 1 := by decide
  have h₁ : labels 1 = labels 0 ∘ Equiv.swap (0 : Fin 2) 1 := by decide
  have he₀ : state G Δ (labels 0) (endpoints r (-x)) = state G Δ (labels 1) (endpoints r x) := by
    rw [h₀, endpoints_neg, state_comp hc _ hg]
  have he₁ : state G Δ (labels 1) (endpoints r (-x)) = state G Δ (labels 0) (endpoints r x) := by
    rw [h₁, endpoints_neg, state_comp hc _ hg]
  simp only [shell, Fin.sum_univ_two, he₀, he₁, sign, cons_val_zero, cons_val_one]
  module

/-- The four signed color orders in the equal-width Gram kernel. -/
def oddPair (K : Kernel 2) (h : ℝ) (u v : Point 2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, sign i * sign j *
    K 4 (Fin.append (labels i) (labels j)) ![h⁻¹ • u, -(h⁻¹ • u), h • v, -(h • v)]

private theorem width_factor (hr : 0 < r) (hs : 0 < s) (hz : 0 < z) (he : z ^ 2 = r * s) :
    r ^ (2 * Δ) * s ^ (2 * Δ) * (r ^ (2 * Δ) * r ^ (2 * Δ))⁻¹ *
      (z / r) ^ (-((4 : ℕ) : ℝ) * Δ) = 1 := by
  have hq : (z / r) ^ 2 = s / r := by
    rw [div_pow, he]
    field_simp
  have hp : (z / r) ^ (-((4 : ℕ) : ℝ) * Δ) = r ^ (2 * Δ) * (s ^ (2 * Δ))⁻¹ := by
    rw [show -((4 : ℕ) : ℝ) * Δ = ((2 : ℕ) : ℝ) * -(2 * Δ) by push_cast; ring,
      Real.rpow_natCast_mul (div_pos hz hr).le, hq, Real.rpow_neg (div_pos hs hr).le,
      Real.div_rpow hs.le hr.le, inv_div, div_eq_mul_inv]
  have h₁ := (Real.rpow_pos_of_pos hr (2 * Δ)).ne'
  have h₂ := (Real.rpow_pos_of_pos hs (2 * Δ)).ne'
  rw [hp]
  field_simp

/-- Two widths with the same product have the same cross Gram kernel. -/
theorem shell_inner (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hr' : r < 1)
    (hs : 0 < s) (hs' : s < 1) (hz : 0 < z) (he : z ^ 2 = r * s)
    (hx : radius x = 1) (hy : radius y = 1) :
    ⟪shell G Δ r x, shell G Δ s y⟫ = oddPair (spin G) z x y := by
  have hz' : z < 1 := by nlinarith [mul_lt_mul_of_pos_right hr' hs]
  have ha {α : Type} (a b c d : α) : Fin.append ![a, b] ![c, d] = ![a, b, c, d] := by
    funext k
    fin_cases k <;> rfl
  rw [shell, shell, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, oddPair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let hu := endpoints_good hr hr' x hx
  let hv := endpoints_good hs hs' y hy
  rw [inner_state hc (labels i) hu (labels j) hv, Radial.pairing]
  have hscale : (hu.word (labels i)).scale Δ = r ^ (2 * Δ) * r ^ (2 * Δ) :=
    Shear.diameter_scale hr hr' ⟨x, hx⟩ 0 Δ
  have hout : (hu.word (labels i)).outer = ![r⁻¹ • x, -(r⁻¹ • x)] :=
    Shear.diameter_outer hr hr' ⟨x, hx⟩ 0
  have h₁ : z / r * z⁻¹ = r⁻¹ := by field_simp
  have h₂ : z / r * z = s := by
    rw [div_mul_eq_mul_div, ← sq, he, mul_div_cancel_left₀ _ hr.ne']
  have hp : Fin.append (hu.word (labels i)).outer (hv.word (labels j)).point =
      fun k => (z / r) • (1 : Tensor).mulVec
        (![z⁻¹ • x, -(z⁻¹ • x), z • y, -(z • y)] k) + 0 := by
    rw [hout]
    refine (ha _ _ (s • y) (-(s • y))).trans ?_
    funext k
    fin_cases k <;> simp [smul_smul, h₁, h₂]
  have hd := Radial.dilate_spin hc (Fin.append (labels i) (labels j))
    (Shear.shell_distinct hz hz' ⟨x, hx⟩ ⟨y, hy⟩) 0 (div_pos hz hr)
  rw [hscale]
  have hl : spin G (2 + 2) (Fin.append (labels i) (labels j))
      (Fin.append (hu.word (labels i)).outer (hv.word (labels j)).point) =
      (z / r) ^ (-((4 : ℕ) : ℝ) * Δ) * spin G 4 (Fin.append (labels i) (labels j))
        ![z⁻¹ • x, -(z⁻¹ • x), z • y, -(z • y)] :=
    (congrArg (fun q : Config 2 4 => spin G 4 (Fin.append (labels i) (labels j)) q) hp).trans hd
  refine (congrArg (fun t => sign j * s ^ (2 * Δ) * (sign i * r ^ (2 * Δ) *
    ((r ^ (2 * Δ) * r ^ (2 * Δ))⁻¹ * t))) hl).trans ?_
  linear_combination (sign i * sign j * spin G 4 (Fin.append (labels i) (labels j))
    ![z⁻¹ • x, -(z⁻¹ • x), z • y, -(z • y)]) * width_factor (Δ := Δ) hr hs hz he

theorem shell_isotropic (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) : Isotropic (shell G Δ r) := by
  intro Q hQ x y hx hy
  rw [shell_inner hc hr hr' hr hr' hr (sq r) ((radius_mulVec hQ x).trans hx)
    ((radius_mulVec hQ y).trans hy), shell_inner hc hr hr' hr hr' hr (sq r) hx hy]
  unfold oddPair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ht := (conformal_spin hc 4 (Fin.append (labels i) (labels j)) _
    (Shear.shell_distinct hr hr' ⟨x, hx⟩ ⟨y, hy⟩)).1 Q 0 1 hQ one_pos
  have hm : (fun k => (1 : ℝ) • Q.mulVec (![r⁻¹ • x, -(r⁻¹ • x), r • y, -(r • y)] k) + 0) =
      ![r⁻¹ • Q.mulVec x, -(r⁻¹ • Q.mulVec x), r • Q.mulVec y, -(r • Q.mulVec y)] := by
    funext k
    fin_cases k <;> simp [mulVec_smul, mulVec_neg]
  rw [hm, Real.one_rpow, one_mul] at ht
  exact congrArg (sign i * sign j * ·) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
