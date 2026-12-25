module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Weight

/-! The quadratic form of item 9 of decay-vanish.md, section four, in finite sums: its real part at
coefficients close to the imaginary axis, and the change from `1 - 1 / M` to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

/-- The form, linear in the products `x`, `y`, `z`, `u` of the variables. -/
def polar {m : ℕ} (γ : ℝ) (E K : Fin m → ℝ) (B : Fin m → Fin m → ℝ) (x : ℝ) (y z : Fin m → ℝ)
    (u : Fin m → Fin m → ℝ) : ℝ :=
  γ * x + ∑ k, E k / γ * y k + ∑ k, K k / γ * z k +
    ∑ k, ∑ l, if k < l then B k l / γ ^ 2 * u k l else 0

/-- The quadratic form. -/
def quad {m : ℕ} (γ : ℝ) (E K : Fin m → ℝ) (B : Fin m → Fin m → ℝ) (x : ℝ) (ω : Fin m → ℝ) : ℝ :=
  polar γ E K B (x ^ 2) (fun k => x * ω k) (fun k => ω k ^ 2) fun k l => ω k * ω l

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L m : ℕ}
  {p : Space} {q : Fin m → Space}

theorem polar_sub {γ : ℝ} {E K : Fin m → ℝ} {B : Fin m → Fin m → ℝ} (t x : ℝ) (y z : Fin m → ℝ)
    (u : Fin m → Fin m → ℝ) :
    polar γ E K B (t - x) (fun k => t - y k) (fun k => t - z k) (fun k l => t - u k l) =
      t * polar γ E K B 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1) - polar γ E K B x y z u := by
  have h1 (k l : Fin m) : (if k < l then B k l / γ ^ 2 * (t - u k l) else 0) =
      t * (if k < l then B k l / γ ^ 2 * 1 else 0) - if k < l then B k l / γ ^ 2 * u k l else 0 := by
    split_ifs <;> ring
  have h2 (a w : Fin m → ℝ) : (∑ k, a k / γ * (t - w k)) =
      t * (∑ k, a k / γ * 1) - ∑ k, a k / γ * w k := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h3 : (∑ k, ∑ l, if k < l then B k l / γ ^ 2 * (t - u k l) else 0) =
      t * (∑ k, ∑ l, if k < l then B k l / γ ^ 2 * 1 else 0) -
        ∑ k, ∑ l, if k < l then B k l / γ ^ 2 * u k l else 0 := by
    simp only [h1,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [polar,polar,polar,h2,h2,h3]
  ring

theorem pairs_ofFn {X : Type*} (g : X → X → ℂ) (v : Fin m → X) :
    pairs g (List.ofFn v) = ∑ k, ∑ l, if k < l then g (v k) (v l) else 0 := by
  induction m with
  | zero => simp [pairs]
  | succ m ih =>
    rw [List.ofFn_succ,pairs,ih,Fin.sum_univ_succ,Fin.sum_univ_succ,List.map_ofFn,List.sum_ofFn]
    simp [Fin.sum_univ_succ]

/-- The real part of the form in front of the double label. -/
theorem upper_re (γ η y : ℝ) (ω : Fin m → ℝ) (x : ℝ × ℕ) :
    (upper i j ν L (γ : ℂ) (⟨η,y⟩ : ℂ) p (List.ofFn fun k => (q k,(⟨η,ω k⟩ : ℂ)⁻¹)) x).re =
      η ^ 2 * quad γ
        (fun k => reading i j ν L [⟨q k,0,.residue true false⟩,⟨p,0,.residue false true⟩] x)
        (fun k => reading i j ν L [⟨q k,0,.double false⟩,⟨p,0,.double true⟩] x)
        (fun k l => reading i j ν L [⟨q l,0,.residue true false⟩,⟨q k,0,.residue true false⟩,
          ⟨p,0,.double true⟩] x) 1 (fun _ => 1) - quad γ
        (fun k => reading i j ν L [⟨q k,0,.residue true false⟩,⟨p,0,.residue false true⟩] x)
        (fun k => reading i j ν L [⟨q k,0,.double false⟩,⟨p,0,.double true⟩] x)
        (fun k l => reading i j ν L [⟨q l,0,.residue true false⟩,⟨q k,0,.residue true false⟩,
          ⟨p,0,.double true⟩] x) y ω := by
  have h1 (a b : ℝ) : ((⟨η,a⟩ : ℂ) * ⟨η,b⟩).re = η ^ 2 - a * b := by
    rw [Complex.mul_re]
    ring
  have h2 (c : ℝ) (a b : ℝ) : ((⟨η,a⟩ : ℂ) * ((⟨η,b⟩ : ℂ) / (γ : ℂ) * (c : ℂ))).re =
      c / γ * (η ^ 2 - a * b) := by
    rw [← h1 a b,← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  have h3 (c : ℝ) (a b : ℝ) : ((⟨η,a⟩ : ℂ) / (γ : ℂ) * ((⟨η,b⟩ : ℂ) / (γ : ℂ) * (c : ℂ))).re =
      c / γ ^ 2 * (η ^ 2 - a * b) := by
    rw [← h1 a b,← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  have h4 (c : ℝ) (a : ℝ) : ((⟨η,a⟩ : ℂ) ^ 2 / (γ : ℂ) * (c : ℂ)).re =
      c / γ * (η ^ 2 - a ^ 2) := by
    rw [sq a,← h1 a a,← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  simp only [quad,one_pow,mul_one]
  rw [← polar_sub]
  simp only [upper,List.map_ofFn,List.sum_ofFn,pairs_ofFn,Function.comp_def,inv_inv,
    Finset.mul_sum,Complex.add_re,Complex.re_sum,Complex.re_ofReal_mul,h2,h4,polar]
  congr 1
  · rw [sq (⟨η,y⟩ : ℂ),h1,sq y]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [h3]
    · rfl

/-- The change of the coefficient. -/
theorem quad_change {α c S : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) (E K ω : Fin m → ℝ)
    (B : Fin m → Fin m → ℝ) :
    quad α E K B (-2 * S) ω = c * quad (c * α) E K B (-(2 / c) * S) ω + (c⁻¹ - 1) *
      (2 * S * ∑ k, E k / α * ω k - ∑ k, ∑ l, if k < l then B k l / α ^ 2 * (ω k * ω l) else 0) := by
  have h1 (x : ℝ) : (∑ k, E k / α * (x * ω k)) = x * ∑ k, E k / α * ω k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 (x : ℝ) : (∑ k, E k / (c * α) * (x * ω k)) = x / c * ∑ k, E k / α * ω k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  have h3 : (∑ k, K k / (c * α) * ω k ^ 2) = c⁻¹ * ∑ k, K k / α * ω k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  have h4 : (∑ k, ∑ l, if k < l then B k l / (c * α) ^ 2 * (ω k * ω l) else 0) =
      c⁻¹ ^ 2 * ∑ k, ∑ l, if k < l then B k l / α ^ 2 * (ω k * ω l) else 0 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · field_simp
    · ring
  rw [quad,quad,polar,polar,h1,h2,h3,h4]
  field_simp
  ring

/-- The inequality in question in terms of the form. -/
theorem star_eq (ε : ℝ) (ω : Fin m → ℝ) (R : ℕ) :
    star i j ν L ε p q ω R = quad (coefficient i j ν R)
      (fun k => read i j ν (taken true L ε p ++ taken false L ε (q k)) R)
      (fun k => read i j ν [.pole true p,.pole false (q k)] R)
      (fun k l => read i j ν (.pole true p :: (taken false L ε (q k) ++ taken false L ε (q l))) R)
      (-2 * ∑ k, ω k * ‖p - q k‖⁻¹) ω := by
  simp only [star,quad,polar,Finset.mul_sum,Finset.sum_div]
  rw [show (4 * coefficient i j ν R * (∑ k, ω k * ‖p - q k‖⁻¹) ^ 2) =
    coefficient i j ν R * (∑ k, -2 * (ω k * ‖p - q k‖⁻¹)) ^ 2 by
      rw [← Finset.mul_sum]
      ring,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum,← Finset.mul_sum]
      ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · ring
    · ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
