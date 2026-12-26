module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Scale

/-! The marked projection from its unmarked bound and the highest common difference, slow/translate.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset MeasureTheory

variable {s w A C u : ℝ} {R r n : ℕ} {p t : ℤ}
  {J : Type} [Fintype J] [DecidableEq J] {X : J → Finset Site} {a : J} {T : Finset J}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {E F : (SpinConfiguration N → ℝ) → ℝ}

theorem mark (h : Region s w A R r p)
    (hx : ∀ a, X a ⊆ portion (slab s w R) A R r p T a)
    (hi : ∀ x ∈ X a, x 0 ∈ levels t u R) (hu : 1/R ≤ u)
    (G : (J → Site) → ℝ) {B : ℝ} (hb : 1 ≤ B)
    (hp : rect (fun a => zone A R r p (a ∈ T)) G ≤ B)
    (he : r ≤ depth A R r → rect (fun _ => inside A R r p) (diff r G) ≤
      ((r:ℝ)^n / depth A R r)^r) :
    rect X G ≤ B * (r:ℝ)^(A+(n:ℝ)+6) * Real.sqrt u := by
  let d := depth A R r
  let q := copies d r n
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr ((by norm_num : 0 < 16).trans_le h.radius)
  have hu' : 0 ≤ u := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  have hb' := zero_le_one.trans hb
  refine pay h hu' hb' ?_
  by_cases hq : 1 ≤ q
  · have hq' : 1 ≤ copies (depth A R r) r n := hq
    rw [max_eq_right hq']
    have hdr := copies_large h.order hq'
    let D := q*r^2
    have hd : D*r^n ≤ depth A R r := copies_upper rfl
    have hd' : D ≤ depth A R r := (Nat.le_mul_of_pos_right D (pow_pos h.order n)).trans hd
    have hy (l) (hl : l ≤ D) (a) (x) (hₓ : x ∈ X a) :=
      zone_slot h hdr (hx a hₓ) (hl.trans hd')
    have hz (l) (hl : l < D) (a) (x) (hₓ : x ∈ X a) :=
      inside_slot h hdr (hx a hₓ) (hl.le.trans hd')
    have hm := normalize (depth_one _ _ _) hd (he hdr)
    refine (interpolate h.order (show q*r^2 ≤ D from le_rfl) hi hu' hy hz G).trans ?_
    have h₁ := pow_le_pow_left₀ (rect_nonneg _ _) hp 2
    have h₂ := pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg D) _) (rect_nonneg _ _)) (hm.trans hb) 2
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)).trans_eq (by ring)
  · have hq' : copies (depth A R r) r n ≤ 1 := le_of_not_ge hq
    rw [max_eq_left hq',Nat.cast_one,one_mul]
    have huR := (div_le_iff₀ hR).mp hu
    have h₁ : 1 ≤ 16*(r:ℝ)^2*(u*R) := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.order')) huR
    have h₂ := (rect_mono (fun a => (hx a).trans (h.zone_mem a)) G).trans hp
    exact (pow_le_pow_left₀ (rect_nonneg _ _) h₂ 2).trans
      (le_mul_of_one_le_left (sq_nonneg B) h₁)

/-- The rough estimate on the highest-order difference, slow/translate.md (3). -/
def Highest (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : ℝ) (R r : ℕ) (p : ℤ) (n : ℕ)
    (E F : (SpinConfiguration N → ℝ) → ℝ) : Prop :=
  let Q := signalAt i j ν R
  ∀ k, 1 ≤ k → k ≤ 2*r →
    rect (fun _ : Fin k => inside A R r p)
      (diff r fun x => F (shifted (state ν.toMeasure) Q (fun y => E (Q y)) x)) ≤
        ((r:ℝ)^n / depth A R r)^r

theorem of_highest (h : Region s w A R r p) (hc : 0 ≤ C)
    (hp : Projected i j ν A R r p C E F)
    (he : r ≤ depth A R r → Highest i j ν A R r p n E F) :
    Distinct i j ν A R r p (slab s w R) (C + (A+n+6)) E F := by
  let Q := signalAt i j ν R
  intro k hk hk' T X hx a t u hu _ hi
  let y : ℝ := 0.30*k + 0.002*r + C*T.card
  have hb : 1 ≤ (r:ℝ)^y := Real.one_le_rpow h.order' (by unfold y; positivity)
  have hm := mark (n := n) h hx hi hu
    (fun x => F (shifted (state ν.toMeasure) Q (fun y => E (Q y)) x)) hb
    (hp k hk hk' T) (fun hr => he hr k hk hk')
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [← Real.rpow_add (Nat.cast_pos.mpr h.order)]
  refine Real.rpow_le_rpow_of_exponent_le h.order' ?_
  have ha : 0 ≤ A + (n:ℝ) + 6 := by linarith [h.height,Nat.cast_nonneg (α := ℝ) n]
  unfold y
  linarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (#T))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
