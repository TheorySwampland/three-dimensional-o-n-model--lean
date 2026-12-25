module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Load
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Scale

/-! The averaged lower bound of the three-point function at a qualified radius,
twoplane/regular.md (2). If the average were small, the few visits of the open chain
to the two outer cubes would not suffice for the difference of the two orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open Tensor (shell)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open Threshold (BoundaryState)

section Sum

variable {X Y V U : Finset Site} {W : ℝ}

private theorem sum_first {f : Site → Site → Site → ℝ}
    (h : ∀ x ∈ X, ∑ v ∈ V, ∑ y ∈ Y, f x v y ≤ W) :
    ∑ x ∈ X, ∑ y ∈ Y, ∑ v ∈ V, ∑ _u ∈ U, f x v y ≤ X.card * (U.card * W) := by
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (h x hx) (Nat.cast_nonneg _)

private theorem sum_second {f : Site → Site → Site → ℝ}
    (h : ∀ x ∈ X, ∑ u ∈ U, ∑ y ∈ Y, f x u y ≤ W) :
    ∑ x ∈ X, ∑ y ∈ Y, ∑ _v ∈ V, ∑ u ∈ U, f x u y ≤ X.card * (V.card * W) := by
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (h x hx) (Nat.cast_nonneg _)

end Sum

/-- A small argument cannot pay a fixed amount. -/
private theorem exists_threshold {c P Q θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, 0 ≤ t → c ≤ P * t + Q * t ^ θ → s ≤ t := by
  have hf : ContinuousAt (fun t : ℝ => P * t + Q * t ^ θ) 0 :=
    (continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 θ (.inr hθ.le)))
  have hz : (fun t : ℝ => P * t + Q * t ^ θ) 0 < c := by
    simpa [Real.zero_rpow hθ.ne'] using hc
  obtain ⟨s,hs,h⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_lt_const hz)
  refine ⟨s,hs,fun t ht hh => ?_⟩
  by_contra hn
  push Not at hn
  exact absurd (h (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg ht])) (not_lt.mpr hh)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The displacements between the four cubes lie in one shell. -/
private theorem in_shell {M k R a δ : ℕ} (hs : Size M k R a δ) (hk : 1 ≤ k) (hM : 8 ≤ M)
    (ha : R < M * a + M) {z : Site} {t : ℕ} (h₁ : a ≤ t) (h₂ : t ≤ R + a)
    (h₃ : t ≤ radius z + 2 * δ) (h₄ : radius z ≤ t + 2 * δ) :
    z ∈ shell ((4 * M : ℝ)⁻¹) 2 R := by
  have hb₁ := hs.far
  have hb₂ := hs.small
  have hb₃ := hs.large
  have hδ : 8 * δ ≤ a := (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8 * k)).trans hb₂
  rw [mem_shell]
  refine ⟨by omega,?_⟩
  have hM₀ : (0:ℝ) < 4 * M := by exact_mod_cast (by omega : 0 < 4 * M)
  rw [inv_mul_le_iff₀ hM₀]
  have h : R ≤ 4 * M * radius z := by
    have : a ≤ 2 * radius z := by omega
    have h₅ := Nat.mul_le_mul_left M this
    have h₆ : M * 1 ≤ M * radius z := Nat.mul_le_mul_left M (by omega)
    calc R ≤ M * a + M := ha.le
      _ ≤ M * (2 * radius z) + M * radius z := by omega
      _ ≤ 4 * M * radius z := by nlinarith
  exact_mod_cast h

/-- The three-point function at a record of the second charge, summed over the two
ordinary ends in a fixed shell. -/
theorem triple_lower (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) (hρ : 0 ≤ ρ)
    (hρ' : ρ < 3) (C₀ : ℝ) : ∃ a : ℝ, 0 < a ∧ ∃ L : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ,
      R₀ ≤ R → IsRecord (double i j ν) ρ C₀ R →
        c * (R:ℝ) ^ 6 * axial i j ν R * double i j ν R ≤
          ∑ u ∈ shell a L R, ∑ v ∈ shell a L R, triple i j ν 0 u v := by
  have p := profile h hij
  obtain ⟨M,k,A,R₁,hM,hk,hA,hMR,h₁⟩ := corner h hij e hρ C₀
  obtain ⟨m,ho,hm,-,hg⟩ := QuantumFieldTheory.SpinField.NonGaussian.NearLeg.exists_order hρ' 0
  obtain ⟨A₁,U,Z,R₂,hA₁,hU,hZ,-,h₂⟩ := load h hij e hρ C₀ hM hk m
  obtain ⟨K,hK,h₃⟩ := Chain.chain_second (ρ := ρ) ho hm hg
  have hm₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  let θ : ℝ := ((m:ℝ) - 2) / ((m:ℝ) - 1)
  let θ' : ℝ := (m:ℝ) / ((m:ℝ) - 1)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have hθθ : θ + θ' = 2 := by
    unfold θ θ'
    rw [← add_div,div_eq_iff (by linarith)]
    ring
  let q : ℝ := ((M * (8 * k) : ℕ) : ℝ)
  have hq : 0 < q := by
    unfold q; exact_mod_cast (by positivity : 0 < M * (8 * k))
  let c := (q ^ 3)⁻¹
  have hc : 0 < c := by positivity
  let F := Z ^ (1 / (m:ℝ)) * (8 * U)
  have hF : 0 < F := by positivity
  obtain ⟨s,hs,ht⟩ := exists_threshold (c := c ^ 2) (P := 4 * A)
    (Q := A₁ * (K * (2 / (A₁ * c)) ^ θ * F ^ θ')) (θ := θ) (by positivity) hθ
  refine ⟨(4 * M : ℝ)⁻¹,by positivity,2,s,hs,max R₁ R₂,fun R hR hrec => ?_⟩
  have hR₁ : 1024 * M ≤ R := hMR.trans ((le_max_left _ _).trans hR)
  have hz := size (k := k) hM hR₁
  have hc₁ := h₁ R ((le_max_left _ _).trans hR) hrec
  have hc₂ := h₃ hij h (h₂ R ((le_max_right _ _).trans hR) hrec)
  have haM : R < M * (R / M) + M := by
    have := Nat.div_add_mod R M
    have := Nat.mod_lt R (by omega : 0 < M)
    omega
  have hδ₁ : R ≤ M * (8 * k) * (2 * (R / (M * (8 * k))) + 1) := by
    have hp : 0 < M * (8 * k) := by positivity
    have := Nat.div_add_mod R (M * (8 * k))
    have := Nat.mod_lt R hp
    nlinarith [Nat.zero_le (M * (8 * k) * (R / (M * (8 * k))))]
  have shells {z : Site} {t : ℕ} := in_shell hz hk hM haM (z := z) (t := t)
  have ha₁ := hz.far
  have ha₂ := hz.small
  have ha₃ := hz.large
  generalize R / (M * (8 * k)) = δ at *
  generalize R / M = a at *
  have hδ : 8 * δ ≤ a := (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8 * k)).trans ha₂
  let S := shell ((4 * M : ℝ)⁻¹) 2 R
  let W := ∑ u ∈ S, ∑ v ∈ S, triple i j ν 0 u v
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p.triple_nonneg _ _ _
  let n : ℝ := (((2 * δ + 1) ^ 3 : ℕ) : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hcard (z : Site) : ((cube z δ).card : ℝ) = n := by rw [card_cube]
  have hgp := p.pos R
  have hb := p.double_pos R
  have hR₀ : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  -- displacements
  have flip {x z : Site} {t : ℕ} (h₁ : a ≤ t) (h₂ : t ≤ R + a) (h₃ : t ≤ radius (z - x) + 2 * δ)
      (h₄ : radius (z - x) ≤ t + 2 * δ) : z - x ∈ S ∧ x - z ∈ S := by
    refine ⟨shells h₁ h₂ h₃ h₄,shells h₁ h₂ ?_ ?_⟩ <;> rwa [radius_comm]
  have dxy {x y} (hx : x ∈ cube 0 δ) (hy : y ∈ cube (axis R) δ) := by
    obtain ⟨-,-,l,l'⟩ := shift_radius (t := R) (zero_add _).symm (mem_cube.mp hx) (mem_cube.mp hy)
    exact flip (by omega) (by omega) l l'
  have dxu {x u} (hx : x ∈ cube 0 δ) (hu : u ∈ cube (axis a) δ) := by
    obtain ⟨-,-,l,l'⟩ := shift_radius (t := a) (zero_add _).symm (mem_cube.mp hx) (mem_cube.mp hu)
    exact flip (by omega) (by omega) l l'
  have dxv {x v} (hx : x ∈ cube 0 δ) (hv : v ∈ cube (axis (R + a)) δ) := by
    obtain ⟨-,-,l,l'⟩ := shift_radius (t := R + a) (zero_add _).symm (mem_cube.mp hx) (mem_cube.mp hv)
    exact flip (by omega) (by omega) l l'
  have dyv {y v} (hy : y ∈ cube (axis R) δ) (hv : v ∈ cube (axis (R + a)) δ) := by
    obtain ⟨-,-,l,l'⟩ := shift_radius (t := a) (axis_add R a) (mem_cube.mp hy) (mem_cube.mp hv)
    exact flip (by omega) (by omega) l l'
  have duy {u y} (hu : u ∈ cube (axis a) δ) (hy : y ∈ cube (axis R) δ) := by
    obtain ⟨-,-,l,l'⟩ := shift_radius (t := R - a)
      (by rw [← axis_add]; congr 1; omega : axis R = axis a + axis (R - a))
      (mem_cube.mp hu) (mem_cube.mp hy)
    exact flip (by omega) (by omega) l l'
  have tri {x : Site} {P Q : Finset Site} (hP : ∀ u ∈ P, u - x ∈ S) (hQ : ∀ v ∈ Q, v - x ∈ S) :
      ∑ u ∈ P, ∑ v ∈ Q, triple i j ν x u v ≤ W := triple_sum h p.triple_nonneg hP hQ
  let g := axial i j ν R
  let b := double i j ν R
  have hg₀ : 0 < g := hgp
  have hb₀ : 0 < b := hb
  let κ := (n ^ 2 * (A₁ * g))⁻¹
  have hκ : 0 < κ := by positivity
  -- the few visits
  have hvis : ∑ x ∈ cube 0 δ ∪ cube (axis R) δ, ∑ p ∈ cube (axis (R + a)) δ ×ˢ cube (axis a) δ,
      κ * triple i j ν x p.1 p.2 ≤ 2 * n * (κ * W) := by
    have hx (x) (hx : x ∈ cube 0 δ ∪ cube (axis R) δ) :
        ∑ p ∈ cube (axis (R + a)) δ ×ˢ cube (axis a) δ, κ * triple i j ν x p.1 p.2 ≤ κ * W := by
      rw [← Finset.mul_sum,Finset.sum_product]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      rcases Finset.mem_union.mp hx with hx | hx
      · exact tri (fun v hv => (dxv hx hv).1) fun u hu => (dxu hx hu).1
      · exact tri (fun v hv => (dyv hx hv).1) fun u hu => (duy hu hx).2
    refine (Finset.sum_le_card_nsmul _ _ _ hx).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Finset.card_union_le (cube 0 δ) (cube (axis R) δ)
    calc ((cube 0 δ ∪ cube (axis R) δ).card : ℝ)
        ≤ (cube 0 δ).card + (cube (axis R) δ).card := by exact_mod_cast this
      _ = 2 * n := by rw [hcard,hcard]; ring
  -- the difference of the two orders
  have hord : κ * (n ^ 4 * (g * b ^ 2) - 4 * A * b * (n ^ 2 * W)) ≤
      ∑ x ∈ cube 0 δ ∪ cube (axis R) δ, ∑ y ∈ cube 0 δ ∪ cube (axis R) δ,
        |∑ p ∈ cube (axis (R + a)) δ ×ˢ cube (axis a) δ, κ *
          (table i j ν {p.1,x,x} {p.2,y,y} - table i j ν {p.2,x,x} {p.1,y,y})| := by
    have hle : ∑ x ∈ cube 0 δ, ∑ y ∈ cube (axis R) δ, ∑ v ∈ cube (axis (R + a)) δ,
        ∑ u ∈ cube (axis a) δ, κ * (g * b ^ 2 - A * b * (triple i j ν y u x + triple i j ν x v y +
          (triple i j ν y v x + triple i j ν x u y))) ≤
        ∑ x ∈ cube 0 δ ∪ cube (axis R) δ, ∑ y ∈ cube 0 δ ∪ cube (axis R) δ,
        |∑ p ∈ cube (axis (R + a)) δ ×ˢ cube (axis a) δ, κ *
          (table i j ν {p.1,x,x} {p.2,y,y} - table i j ν {p.2,x,x} {p.1,y,y})| := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      refine Finset.sum_le_sum fun x hx => le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_right fun _ _ _ => abs_nonneg _)
      refine Finset.sum_le_sum fun y hy => le_trans ?_ (le_abs_self _)
      rw [Finset.sum_product]
      exact Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (hc₁ x hx y hy u hu v hv) hκ.le
    have hH : ∑ x ∈ cube 0 δ, ∑ y ∈ cube (axis R) δ, ∑ v ∈ cube (axis (R + a)) δ,
        ∑ u ∈ cube (axis a) δ, (triple i j ν y u x + triple i j ν x v y +
          (triple i j ν y v x + triple i j ν x u y)) ≤ 4 * (n ^ 2 * W) := by
      have t₁ := (Finset.sum_comm (s := cube 0 δ) (t := cube (axis R) δ)
        (f := fun x y => ∑ _v ∈ cube (axis (R + a)) δ, ∑ u ∈ cube (axis a) δ,
          triple i j ν y u x)).trans_le
        (sum_second (f := fun y u x => triple i j ν y u x) fun y hy =>
          tri (fun u hu => (duy hu hy).2) fun x hx => (dxy hx hy).2)
      have t₂ := sum_first (X := cube 0 δ) (U := cube (axis a) δ)
        (f := fun x v y => triple i j ν x v y) fun x hx =>
          tri (fun v (hv : v ∈ cube (axis (R + a)) δ) => (dxv hx hv).1)
            fun y (hy : y ∈ cube (axis R) δ) => (dxy hx hy).1
      have t₃ := (Finset.sum_comm (s := cube 0 δ) (t := cube (axis R) δ)
        (f := fun x y => ∑ v ∈ cube (axis (R + a)) δ, ∑ _u ∈ cube (axis a) δ,
          triple i j ν y v x)).trans_le
        (sum_first (f := fun y v x => triple i j ν y v x) fun y hy =>
          tri (fun v hv => (dyv hy hv).1) fun x hx => (dxy hx hy).2)
      have t₄ := sum_second (X := cube 0 δ) (V := cube (axis (R + a)) δ)
        (f := fun x u y => triple i j ν x u y) fun x hx =>
          tri (fun u (hu : u ∈ cube (axis a) δ) => (dxu hx hu).1)
            fun y (hy : y ∈ cube (axis R) δ) => (dxy hx hy).1
      simp only [hcard] at t₁ t₂ t₃ t₄
      simp only [Finset.sum_add_distrib]
      linarith only [t₁,t₂,t₃,t₄]
    refine le_trans ?_ hle
    simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hcard]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    have := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ A * b)
    linarith only [this]
  have hfin := hord.trans hc₂
  -- everything in units of the scale
  have hncR : c * (R:ℝ) ^ 3 ≤ n := by
    have h₅ : (R:ℝ) ≤ q * ((2 * δ + 1 : ℕ) : ℝ) := by unfold q; exact_mod_cast hδ₁
    have h₆ := pow_le_pow_left₀ hR₀.le h₅ 3
    have h₇ : n = ((2 * δ + 1 : ℕ) : ℝ) ^ 3 := by unfold n; push_cast; ring
    rw [show c * (R:ℝ) ^ 3 = (R:ℝ) ^ 3 / q ^ 3 by unfold c; ring,div_le_iff₀ (by positivity),h₇]
    linarith [h₆,mul_pow q ((2 * δ + 1 : ℕ) : ℝ) 3]
  let I := W / ((R:ℝ) ^ 6 * (g * b))
  have hgb : 0 < g * b := mul_pos hgp hb
  have hI : 0 ≤ I := by positivity
  have hWI : W = I * ((R:ℝ) ^ 6 * (g * b)) := by unfold I; field_simp
  have hRb : 0 < (R:ℝ) ^ 3 * b := by positivity
  have hvis' : ∑ x ∈ cube 0 δ ∪ cube (axis R) δ, ∑ p ∈ cube (axis (R + a)) δ ×ˢ cube (axis a) δ,
      κ * triple i j ν x p.1 p.2 ≤ 2 / (A₁ * c) * I * ((R:ℝ) ^ 3 * b) := by
    refine hvis.trans ?_
    rw [hWI,show 2 * n * (κ * (I * ((R:ℝ) ^ 6 * (g * b)))) =
      2 * I * (R:ℝ) ^ 6 * b / (n * A₁) by unfold κ; field_simp,div_le_iff₀ (by positivity)]
    calc 2 * I * (R:ℝ) ^ 6 * b = 2 / (A₁ * c) * I * ((R:ℝ) ^ 3 * b) * ((c * (R:ℝ) ^ 3) * A₁) := by
          field_simp
      _ ≤ _ := by gcongr
  have hvis₀ : 0 ≤ ∑ x ∈ cube 0 δ ∪ cube (axis R) δ,
      ∑ p ∈ cube (axis (R + a)) δ ×ˢ cube (axis a) δ, κ * triple i j ν x p.1 p.2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg hκ.le (p.triple_nonneg _ _ _)
  have hup := Real.rpow_le_rpow hvis₀ hvis' hθ.le
  have hsize : Z ^ (1 / (m:ℝ)) * (((2 * R : ℕ) : ℝ) ^ 3 * (U * b)) = F * ((R:ℝ) ^ 3 * b) := by
    unfold F; push_cast; ring
  have hright : κ * (n ^ 4 * (g * b ^ 2) - 4 * A * b * (n ^ 2 * W)) ≤
      K * ((2 / (A₁ * c)) ^ θ * I ^ θ * F ^ θ') * ((R:ℝ) ^ 3 * b) ^ 2 := by
    refine hfin.trans ?_
    rw [hsize]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup hK.le)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hRb.le,Real.mul_rpow (by positivity) hI,
      Real.mul_rpow hF.le hRb.le,← Real.rpow_two ((R:ℝ) ^ 3 * b),← hθθ,
      Real.rpow_add hRb]
    ring
  have hleft : (c ^ 2 - 4 * A * I) * (((R:ℝ) ^ 3 * b) ^ 2 / A₁) ≤
      κ * (n ^ 4 * (g * b ^ 2) - 4 * A * b * (n ^ 2 * W)) := by
    have he : κ * (n ^ 4 * (g * b ^ 2) - 4 * A * b * (n ^ 2 * W)) =
        (n ^ 2 - 4 * A * I * (R:ℝ) ^ 6) * (b ^ 2 / A₁) := by
      rw [hWI]; unfold κ; field_simp
    rw [he,show (c ^ 2 - 4 * A * I) * (((R:ℝ) ^ 3 * b) ^ 2 / A₁) =
      ((c * (R:ℝ) ^ 3) ^ 2 - 4 * A * I * (R:ℝ) ^ 6) * (b ^ 2 / A₁) by ring]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (by positivity)
    exact pow_le_pow_left₀ (by positivity) hncR 2
  have hkey : c ^ 2 ≤ 4 * A * I + A₁ * (K * (2 / (A₁ * c)) ^ θ * F ^ θ') * I ^ θ := by
    have h₅ := hleft.trans hright
    have h₆ : 0 < ((R:ℝ) ^ 3 * b) ^ 2 / A₁ := by positivity
    have h₇ : K * ((2 / (A₁ * c)) ^ θ * I ^ θ * F ^ θ') * ((R:ℝ) ^ 3 * b) ^ 2 =
        A₁ * (K * (2 / (A₁ * c)) ^ θ * F ^ θ') * I ^ θ * (((R:ℝ) ^ 3 * b) ^ 2 / A₁) := by
      field_simp
    rw [h₇] at h₅
    linarith [le_of_mul_le_mul_right h₅ h₆]
  have hsI := ht I hI hkey
  change s * (R:ℝ) ^ 6 * g * b ≤ W
  rw [hWI]
  calc s * (R:ℝ) ^ 6 * g * b = s * ((R:ℝ) ^ 6 * (g * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsI (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
