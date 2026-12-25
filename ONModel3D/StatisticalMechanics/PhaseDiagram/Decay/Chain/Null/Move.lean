module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Scene

/-! The two movements of the slab principle, item 3 of the survey. One outer observable
returns along the axis `a`, or along a diagonal of the axes `a` and `b`, by the descent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {κ δ L c M η : ℝ} {R w : ℕ}
  {A : Finset Site} {O : SpinConfiguration N → ℂ} {B : Bool → Finset Site}
  {X : Bool → SpinConfiguration N → ℂ} {a b : Fin 3} {s : ℤ}

/-- Descent for the mean of the product, one step of the shift being `v`. The plane separates
the side `t` from the slab and the other side, with a margin `r`. -/
theorem joint_descend (hr : IsReflectionPositiveState ν.toMeasure) (hM : 0 ≤ M) (hη : 0 < η)
    (K : ℕ) : ∃ (ζ : ℝ) (K' : ℕ), 0 < ζ ∧
      ∀ (κ δ L c : ℝ) (R w : ℕ) (A : Finset Site) (O : SpinConfiguration N → ℂ)
        (B : Bool → Finset Site) (X : Bool → SpinConfiguration N → ℂ) (a b : Fin 3) (s : ℤ),
        Scene κ δ L c R w A O B X a b s → ∀ (Λ : ℝ), Checked ν (κ / 8) Λ R A O B X M →
        ∀ (m : Normal) (k : ℤ) (t : Bool) (u v : Site), |(k:ℝ)| ≤ Λ * R → ‖u‖ ≤ Λ * R →
        ‖v‖ ≤ Λ * R → (∀ x ∈ A, sgn t * m.ht x + κ / 8 * R ≤ (sgn t * k : ℝ)) →
        (∀ x ∈ B (!t), sgn t * m.ht (u + x) + κ / 8 * R ≤ (sgn t * k : ℝ)) →
        (∀ x ∈ B t, (sgn t * k : ℝ) + κ / 8 * R ≤ sgn t * m.ht (v + x)) →
        (∀ x ∈ B (!t), ∀ y ∈ A, κ / 8 * R ≤ dist (u + x) y) →
        (∀ l, K ≤ l → l ≤ K' →
          |joint ν O X t (sgn t • ((w * l : ℕ) : ℤ) • m.v + v) u| ≤ ζ) →
        |joint ν O X t (sgn t • (w:ℤ) • m.v + v) u| ≤ η := by
  obtain ⟨ζ,K',hζ,h1⟩ := descend hr hM hη K
  refine ⟨ζ,K',hζ,fun κ δ L c R w A O B X a b s hS Λ hT m k t u v hk hu hv hA hu' hv' hd h2 => ?_⟩
  have hκ : 0 ≤ κ / 8 * R := by
    have := hS.pos
    positivity
  have h3 (y : Site) : pairing ν (fun σ => O σ * moved (X (!t)) u σ) (moved (X t) v) y =
      joint ν O X t (y + v) u := by
    simp only [pairing,joint,moved]
    congr 2
    funext σ
    congr 2
    funext x
    simp only [Function.comp_apply,add_assoc]
  have h4 (y : ℤ) : (if t then y ≤ k else k ≤ y) ↔ sgn t * y ≤ (sgn t * k : ℝ) := by
    cases t <;> simp [sgn]
  have h5 (y : ℤ) : (if t then k ≤ y else y ≤ k) ↔ (sgn t * k : ℝ) ≤ sgn t * y := by
    cases t <;> simp [sgn]
  have h6 := h1 m t w k (↑A ∪ (u + ·) '' ↑(B (!t))) ((v + ·) '' ↑(B t))
    (fun σ => O σ * moved (X (!t)) u σ) (moved (X t) v)
    (A.finite_toSet.union ((B (!t)).finite_toSet.image _)) ((B t).finite_toSet.image _)
    (fun x hx => (h4 _).mpr (by
      rcases hx with hx | ⟨y,hy,rfl⟩
      · linarith [hA x hx]
      · linarith [hu' y hy]))
    (fun x hx => (h5 _).mpr (by
      obtain ⟨y,hy,rfl⟩ := hx
      linarith [hv' y hy]))
    (hS.smooth.mul (continuous_moved (hS.smooth' _) u)) (continuous_moved (hS.smooth' _) v)
    (fun σ τ h => by
      rw [hS.local_ σ τ (h.mono Set.subset_union_left),
        moved_congr (hS.local' _) u (h.mono Set.subset_union_right)])
    (fun σ τ h => moved_congr (hS.local' _) v h)
    (hT.inner m k (!t) u _ (sgn_mem t) hk hu hA hu' hd)
    (hT.outer m k t v (-(sgn t : ℝ)) (by rcases sgn_mem t with h | h <;> simp [h]) hk hv
      fun x hx => by linarith [hv' x hx])
  simp only [h3] at h6
  exact h6 h2

/-- The integer next to a real number. -/
private theorem exists_plane (z : ℝ) : ∃ k : ℤ, |(k:ℝ) - z| ≤ 1 :=
  ⟨⌊z⌋,abs_le.mpr ⟨by linarith [Int.lt_floor_add_one z],by linarith [Int.floor_le z]⟩⟩

/-- The return along the axis `a`, the other side at `p'` steps. -/
theorem axis_move (hr : IsReflectionPositiveState ν.toMeasure) (hM : 0 ≤ M) (hη : 0 < η)
    (P : ℕ) : ∃ (ζ : ℝ) (K' : ℕ), 0 < ζ ∧
      ∀ (κ δ L c : ℝ) (R w : ℕ) (A : Finset Site) (O : SpinConfiguration N → ℂ)
        (B : Bool → Finset Site) (X : Bool → SpinConfiguration N → ℂ) (a b : Fin 3) (s : ℤ),
        Scene κ δ L c R w A O B X a b s → ∀ (Λ : ℝ), Checked ν (κ / 8) Λ R A O B X M →
        ∀ (t : Bool) (p' : ℕ), 2 * L + 3 * δ + 1 + κ * (p' + 2) ≤ Λ →
        (∀ p : ℕ, P ≤ p → p ≤ K' →
          |joint ν O X t (go a b s w t p 0) (go a b s w (!t) p' 0)| ≤ ζ) →
        |joint ν O X t (go a b s w t 0 0) (go a b s w (!t) p' 0)| ≤ η := by
  obtain ⟨ζ,K',hζ,h1⟩ := joint_descend (N := N) hr hM hη (P + 1)
  refine ⟨ζ,K',hζ,fun κ δ L c R w A O B X a b s hS Λ hT t p' hΛ h2 => ?_⟩
  have hR := hS.radius_pos
  have hκ := hS.pos
  have hδ := hS.le
  have hL := (abs_nonneg c).trans hS.center
  have hsz := hS.size
  have hw := hS.upper
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have hδR : κ * R ≤ δ * R := mul_le_mul_of_nonneg_right hδ (by linarith)
  have hst : ((sgn t : ℤ) : ℝ) * sgn t = 1 := by rcases sgn_mem t with h | h <;> simp [h]
  have hsn : ((sgn (!t) : ℤ) : ℝ) = -sgn t := by cases t <;> simp [sgn]
  obtain ⟨k,hk⟩ := exists_plane (2 * (c * R) + sgn t * (3 * (δ * R)))
  have hk' : |(sgn t : ℝ) * k - (sgn t * (2 * (c * R)) + 3 * (δ * R))| ≤ 1 := by
    rw [← sgn_abs t] at hk
    refine le_trans (le_of_eq ?_) hk
    congr 1
    linear_combination (3 * (δ * R)) * hst
  rw [abs_le] at hk'
  have hg (l : ℕ) (q : ℤ) (hq : (l:ℤ) = q + 1) : sgn t • ((w * l : ℕ) : ℤ) • (Normal.axis a).v +
      go a b s w t (-1) 0 = go a b s w t q 0 := by
    funext y
    simp only [Normal.axis_v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,go,Pi.single_apply]
    push_cast
    rw [hq]
    split_ifs <;> ring
  have h3 := h1 κ δ L c R w A O B X a b s hS Λ hT (.axis a) k t (go a b s w (!t) p' 0)
    (go a b s w t (-1) 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h4 := hg 1 0 rfl
    rw [mul_one] at h4
    rwa [h4] at h3
  · have h4 : |c * R| ≤ L * R := by
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right hS.center (by linarith)
    have h5 : |(sgn t : ℝ) * (3 * (δ * R))| = 3 * (δ * R) := by
      rw [sgn_abs,abs_of_nonneg (by linarith)]
    have h6 : 0 ≤ κ * (p' + 2) * R := by positivity
    rw [abs_le] at hk h4 ⊢
    have h7 := abs_le.mp h5.le
    constructor <;> nlinarith
  · refine (hS.norm_go _ _ _).trans ?_
    simp only [Int.cast_natCast,Nat.abs_cast,Int.cast_zero,abs_zero,mul_zero,add_zero]
    have : (0:ℝ) ≤ (Λ - p' * κ) * R := mul_nonneg (by nlinarith) (by linarith)
    linarith
  · refine (hS.norm_go _ _ _).trans ?_
    have : (0:ℝ) ≤ (Λ - κ) * R := mul_nonneg (by nlinarith [mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) p')]) (by linarith)
    simp only [Int.cast_neg,Int.cast_one,abs_neg,abs_one,Int.cast_zero,abs_zero,mul_zero,add_zero]
    linarith
  · intro x hx
    have h4 := abs_le.mp (hS.inside x hx).2
    simp only [Normal.axis_ht,Int.cast_mul,Int.cast_ofNat]
    rcases sgn_mem t with ht | ht <;> rw [ht] at hk' ⊢ <;> linarith [h4.1,h4.2,hk'.1,hk'.2]
  · intro x hx
    have h4 := (hS.outside _ x hx).2
    simp only [Normal.axis_ht,Int.cast_mul,Int.cast_ofNat]
    rw [Scene.go_a,hsn]
    rw [hsn] at h4
    have h5 : (0:ℝ) ≤ (p':ℝ) * w := by positivity
    push_cast
    rcases sgn_mem t with ht | ht <;> rw [ht] at hk' h4 ⊢ <;> linarith [hk'.1,hk'.2]
  · intro x hx
    have h4 := (hS.outside _ x hx).2
    simp only [Normal.axis_ht,Int.cast_mul,Int.cast_ofNat]
    rw [Scene.go_a]
    push_cast
    rcases sgn_mem t with ht | ht <;> rw [ht] at hk' h4 ⊢ <;> linarith [hk'.1,hk'.2]
  · exact fun x hx y hy => hS.far (!t) (by omega) hx hy
  · intro l hl hl'
    obtain ⟨p,rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1,by omega⟩
    rw [hg (p + 1) p (by push_cast; ring)]
    exact h2 p (by omega) (by omega)

/-- The return along the diagonal, the other side at `p'` steps along the axis and `q'`
diagonal steps. The side `t` is already far along the axis. -/
theorem diag_move (hr : IsReflectionPositiveState ν.toMeasure) (hM : 0 ≤ M) (hη : 0 < η)
    (P : ℕ) : ∃ (ζ : ℝ) (K' : ℕ), 0 < ζ ∧
      ∀ (κ δ L c : ℝ) (R w : ℕ) (A : Finset Site) (O : SpinConfiguration N → ℂ)
        (B : Bool → Finset Site) (X : Bool → SpinConfiguration N → ℂ) (a b : Fin 3) (s : ℤ),
        Scene κ δ L c R w A O B X a b s → ∀ (Λ : ℝ), Checked ν (κ / 8) Λ R A O B X M →
        ∀ (t : Bool) (p p' q' : ℕ), (4 * L + 4 * δ) * R ≤ p * w →
        2 * L + 2 * δ + 1 + κ * (p + p' + 2 * q' + 2) ≤ Λ →
        (∀ q : ℕ, P ≤ q → q ≤ K' →
          |joint ν O X t (go a b s w t p q) (go a b s w (!t) p' q')| ≤ ζ) →
        |joint ν O X t (go a b s w t p 0) (go a b s w (!t) p' q')| ≤ η := by
  obtain ⟨ζ,K',hζ,h1⟩ := joint_descend (N := N) hr hM hη (P + 1)
  refine ⟨ζ,K',hζ,fun κ δ L c R w A O B X a b s hS Λ hT t p p' q' hp hΛ h2 => ?_⟩
  have hR := hS.radius_pos
  have hκ := hS.pos
  have hδ := hS.le
  have hL := (abs_nonneg c).trans hS.center
  have hsz := hS.size
  have hw := hS.upper
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have hδR : κ * R ≤ δ * R := mul_le_mul_of_nonneg_right hδ (by linarith)
  have hLR : 0 ≤ L * R := mul_nonneg hL (by linarith)
  have hst : ((sgn t : ℤ) : ℝ) * sgn t = 1 := by rcases sgn_mem t with h | h <;> simp [h]
  have hst' : sgn t * sgn t = 1 := by cases t <;> simp [sgn]
  have hsn : ((sgn (!t) : ℤ) : ℝ) = -sgn t := by cases t <;> simp [sgn]
  have hss : (s:ℝ) * s = 1 := by rcases hS.sign with h | h <;> simp [h]
  have hts : sgn t * s = 1 ∨ sgn t * s = -1 := by
    rcases hS.sign with h | h <;> cases t <;> simp [sgn,h]
  obtain ⟨k,hk⟩ := exists_plane (sgn t * ((2 * L + 2 * δ) * R))
  have hk' : |(sgn t : ℝ) * k - (2 * L + 2 * δ) * R| ≤ 1 := by
    rw [← sgn_abs t] at hk
    refine le_trans (le_of_eq ?_) hk
    congr 1
    linear_combination ((2 * L + 2 * δ) * R) * hst
  rw [abs_le] at hk'
  let m := Normal.diag a b hS.ne (sgn t * s) hts
  have hht (x : Site) : (sgn t : ℝ) * m.ht x = sgn t * x a + s * x b := by
    have : m.ht x = x a + sgn t * s * x b := Normal.diag_ht a b hS.ne _ hts x
    rw [this]
    push_cast
    linear_combination (s * x b : ℝ) * hst
  have hxs (x : Site) (hx : ‖x‖ ≤ L * R) :
      |(sgn t : ℝ) * x a| ≤ L * R ∧ |(s:ℝ) * x b| ≤ L * R := by
    refine ⟨(sgn_abs t _).trans_le ((coord_le x a).trans hx),?_⟩
    have : |(s:ℝ) * x b| = |(x b : ℝ)| := by rcases hS.sign with h | h <;> simp [h]
    exact this.trans_le ((coord_le x b).trans hx)
  have hg (l : ℕ) (q : ℤ) (hq : (l:ℤ) = q + 1) : sgn t • ((w * l : ℕ) : ℤ) • m.v +
      go a b s w t p (-1) = go a b s w t p q := by
    have hv : m.v = Pi.single a 1 + Pi.single b (sgn t * s) := Normal.diag_v a b hS.ne _ hts
    funext y
    simp only [hv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,go,Pi.single_apply]
    push_cast
    rw [hq]
    by_cases hya : y = a
    · have : y ≠ b := fun h => hS.ne (hya.symm.trans h)
      simp only [hya,ite_true,hS.ne,ite_false]
      ring
    · by_cases hyb : y = b
      · simp only [hyb,hS.ne.symm,ite_false,ite_true]
        linear_combination (s * w * (q + 1)) * hst'
      · simp [hya,hyb]
  have h3 := h1 κ δ L c R w A O B X a b s hS Λ hT m k t (go a b s w (!t) p' q')
    (go a b s w t p (-1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h4 := hg 1 0 rfl
    rw [mul_one] at h4
    rwa [h4] at h3
  · have h5 : |(sgn t : ℝ) * ((2 * L + 2 * δ) * R)| = (2 * L + 2 * δ) * R := by
      rw [sgn_abs,abs_of_nonneg (by nlinarith)]
    have h6 : 0 ≤ κ * (p + p' + 2 * q' + 2) * R := by positivity
    have h7 := abs_le.mp h5.le
    have h8 := mul_le_mul_of_nonneg_right hΛ (by linarith : (0:ℝ) ≤ R)
    rw [abs_le] at hk ⊢
    constructor <;> nlinarith
  · refine (hS.norm_go _ _ _).trans ?_
    simp only [Int.cast_natCast,Nat.abs_cast]
    have h8 := mul_le_mul_of_nonneg_right hΛ (by linarith : (0:ℝ) ≤ R)
    have h9 : 0 ≤ (2 * L + 2 * δ + 1 + κ * (p + 2)) * R := by
      have : 0 ≤ δ := hκ.le.trans hδ
      positivity
    nlinarith
  · refine (hS.norm_go _ _ _).trans ?_
    simp only [Int.cast_natCast,Nat.abs_cast,Int.cast_neg,Int.cast_one,abs_neg,abs_one,mul_one]
    have h8 := mul_le_mul_of_nonneg_right hΛ (by linarith : (0:ℝ) ≤ R)
    have h9 : 0 ≤ (2 * L + 2 * δ + 1 + κ * (p' + 2 * q')) * R := by
      have : 0 ≤ δ := hκ.le.trans hδ
      positivity
    nlinarith
  · intro x hx
    obtain ⟨h4,h5⟩ := hxs x (hS.inside x hx).1
    rw [hht]
    linarith [(abs_le.mp h4).2,(abs_le.mp h5).2,hk'.1]
  · intro x hx
    obtain ⟨h4,h5⟩ := hxs x (hS.outside _ x hx).1
    have h6 : (0:ℝ) ≤ (p':ℝ) * w := by positivity
    rw [hht,Scene.go_a,hS.go_b,hsn]
    push_cast
    have h7 : (sgn t : ℝ) * (-(sgn t : ℝ) * ((p' + q') * w) + x a) + s * (s * (q' * w) + x b) =
        sgn t * x a + s * x b - p' * w := by
      linear_combination (-((p' + q') * w) : ℝ) * hst + (q' * w : ℝ) * hss
    rw [h7]
    linarith [(abs_le.mp h4).2,(abs_le.mp h5).2,hk'.1]
  · intro x hx
    obtain ⟨h4,h5⟩ := hxs x (hS.outside _ x hx).1
    rw [hht,Scene.go_a,hS.go_b]
    push_cast
    have h7 : (sgn t : ℝ) * ((sgn t : ℝ) * ((p + -1) * w) + x a) + s * (s * (-1 * w) + x b) =
        sgn t * x a + s * x b + p * w - 2 * w := by
      linear_combination ((p + -1) * w : ℝ) * hst + (-1 * w : ℝ) * hss
    rw [h7]
    linarith [(abs_le.mp h4).1,(abs_le.mp h5).1,hk'.2]
  · exact fun x hx y hy => hS.far (!t) (by omega) hx hy
  · intro l hl hl'
    obtain ⟨q,rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1,by omega⟩
    rw [hg (q + 1) q (by push_cast; ring)]
    exact h2 q (by omega) (by omega)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
