module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Slice

/-!
# Induction on the number of currents

A conformal motion maps the two spins which split a current to two spins
which split the image current. Such a word has one current less. The
change of the width turns the weights of the two spins into the weight
two of a current.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Function Filter
open scoped Topology

open CurrentStressKernel (transform dimension)

variable {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed}
    {τ : Point 2 → Point 2} {A : Point 2 → Frame 2} {r : Point 2 → ℝ} {D : Set (Point 2)} {n : ℕ}

/-- The width of a pair compensates the two spin weights up to weight two. -/
theorem width_factor {a b h w : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hw : 0 < w)
    (hab : a * b = (w / h) ^ 2) (Δ : ℝ) :
    (2 * w) ^ (2 * Δ - 2) * (a ^ (-Δ) * b ^ (-Δ)) =
      (w / h) ^ (-2 : ℝ) * (2 * h) ^ (2 * Δ - 2) := by
  have hq : 0 < w / h := div_pos hw hh
  have he : 2 * w = (w / h) * (2 * h) := by field_simp
  rw [← Real.mul_rpow ha.le hb.le, hab, he, Real.mul_rpow hq.le (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hq.le, mul_right_comm, ← Real.rpow_add hq]
  congr 2
  push_cast
  ring

/-- The covariance identity for a word which starts with two spins. -/
theorem holds_spins {a b : Fin 2} {l : Fin n → Label} {p q : Point 2} {y : Config 2 n}
    (h : Holds G Δ τ A r (Fin.cons (spin a) (Fin.cons (spin b) l)) (Fin.cons p (Fin.cons q y))) :
    G (n + 2) (Fin.cons (spin a) (Fin.cons (spin b) fun i => transform (A (y i)) (l i)))
        (Fin.cons (τ p) (Fin.cons (τ q) (τ ∘ y))) =
      (r p ^ (-Δ) * r q ^ (-Δ)) * (∏ i, r (y i) ^ (-dimension (fun _ => Δ) (l i))) *
        G (n + 2) (Fin.cons (spin a) (Fin.cons (spin b) l)) (Fin.cons p (Fin.cons q y)) := by
  have hl : (fun i : Fin (n + 2) => transform (A ((Fin.cons p (Fin.cons q y) : Config 2 (n + 2)) i))
      ((Fin.cons (spin a) (Fin.cons (spin b) l) : Fin (n + 2) → Label) i)) =
        Fin.cons (spin a) (Fin.cons (spin b) fun i => transform (A (y i)) (l i)) := by
    funext i
    refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i
  have hx : τ ∘ (Fin.cons p (Fin.cons q y) : Config 2 (n + 2)) =
      Fin.cons (τ p) (Fin.cons (τ q) (τ ∘ y)) := by
    funext i
    refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i
  rw [Holds, hl, hx, Fin.prod_univ_succ, Fin.prod_univ_succ] at h
  rw [h, mul_assoc (r p ^ (-Δ))]
  rfl

/-- One current along a unit direction, by induction from two spins. -/
theorem holds_axial (hm : Motion τ A r D) (hs : IsSplit Δ Bj Bt P Q G) {v : Point 2}
    (hv : radius v = 1) (l : Fin n → Label) {x : Config 2 (n + 1)} (hx : Injective x)
    (hD : ∀ i, x i ∈ D)
    (ih : ∀ (a b : Fin 2) (y : Config 2 (n + 2)), Injective y → (∀ i, y i ∈ D) →
      Holds G Δ τ A r (Fin.cons (spin a) (Fin.cons (spin b) l)) y) :
    Holds G Δ τ A r (Fin.cons (axial v) l) x := by
  obtain ⟨c, u, w, hc, hu, hw, hq, he⟩ := hm.pair (x 0) (hD 0) v hv
  have hx' : Injective (τ ∘ x) := fun i j hij => hx (hm.injective (hD i) (hD j) hij)
  let l' : Fin n → Label := fun i => transform (A (Fin.tail x i)) (l i)
  let y : ℝ → Config 2 (n + 1) := fun h => Fin.cons (c h) (τ ∘ Fin.tail x)
  let R : ℝ := ∏ i, r (Fin.tail x i) ^ (-dimension (fun _ => Δ) (l i))
  have hy : Tendsto y (𝓝[>] 0) (𝓝 (τ ∘ x)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hc
    · exact tendsto_const_nhds
  have h₁ := splitPair_moving hs l' (he.mono fun h hh => hh.1) hu hw hy hx'
  have h₂ := splitPair_moving hs l (F := 𝓝[>] (0 : ℝ)) (v := fun _ => v) (w := fun h => h)
    (x := fun _ => x) (.of_forall fun _ => hv) tendsto_const_nhds tendsto_id tendsto_const_nhds hx
  have hf : Tendsto (fun h => (w h / h) ^ (-2 : ℝ) * R) (𝓝[>] 0)
      (𝓝 (r (x 0) ^ (-2 : ℝ) * R)) :=
    (hq.rpow_const (.inl (hm.positive _ (hD 0)).ne')).mul_const R
  have hi : ∀ᶠ h in 𝓝[>] (0 : ℝ), Injective
      (Fin.cons (x 0 - h • v) (Fin.cons (x 0 + h • v) (Fin.tail x)) : Config 2 (n + 2)) := by
    have hn : radius (-v) = 1 := (Stress.Geometry.radius_neg v).trans hv
    have hx₀ : Injective (Fin.cons (x 0) (Fin.tail x) : Config 2 (n + 1)) := by
      rwa [Fin.cons_self_tail]
    refine (Stress.Inversion.eventually_pair hx₀ hn).mono fun h hh => ?_
    simpa only [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using hh
  have hlim := tendsto_nhds_unique h₁ ((hf.mul h₂).congr' ?_)
  · have hl : (fun i => transform (A (x i)) ((Fin.cons (axial v) l : Fin (n + 1) → Label) i)) =
        Fin.cons (axial ((A (x 0)).mulVec v)) l' :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [Holds, hl, hlim, Fin.prod_univ_succ]
    rfl
  · filter_upwards [he, hi, self_mem_nhdsWithin, hw.eventually self_mem_nhdsWithin]
      with h hh hi hpos hwp
    obtain ⟨-, ⟨hm', hp'⟩, hminus, hplus, hr⟩ := hh
    have hall : ∀ i, (Fin.cons (x 0 - h • v) (Fin.cons (x 0 + h • v) (Fin.tail x)) :
        Config 2 (n + 2)) i ∈ D :=
      fun i => Fin.cases hm' (fun i => Fin.cases hp' (fun i => hD i.succ) i) i
    have h₀ := holds_spins (ih 0 1 _ hi hall)
    have h₃ := holds_spins (ih 1 0 _ hi hall)
    rw [hminus, hplus] at h₀ h₃
    have hk := width_factor (hm.positive _ hm') (hm.positive _ hp') hpos hwp hr Δ
    symm
    change (2 * w h) ^ (2 * Δ - 2) / (8 * Real.pi * Bj) *
      (G (n + 2) (Fin.cons (spin 0) (Fin.cons (spin 1) l'))
          (Fin.cons (c h - w h • u h) (Fin.cons (c h + w h • u h) (τ ∘ Fin.tail x))) -
        G (n + 2) (Fin.cons (spin 1) (Fin.cons (spin 0) l'))
          (Fin.cons (c h - w h • u h) (Fin.cons (c h + w h • u h) (τ ∘ Fin.tail x)))) = _
    rw [h₀, h₃, splitPair]
    dsimp only
    linear_combination (R / (8 * Real.pi * Bj) *
      (G (n + 2) (Fin.cons (spin 0) (Fin.cons (spin 1) l))
          (Fin.cons (x 0 - h • v) (Fin.cons (x 0 + h • v) (Fin.tail x))) -
        G (n + 2) (Fin.cons (spin 1) (Fin.cons (spin 0) l))
          (Fin.cons (x 0 - h • v) (Fin.cons (x 0 + h • v) (Fin.tail x))))) * hk

/-- The order of the insertions does not matter. -/
theorem holds_permutation (hs : IsSplit Δ Bj Bt P Q G) {l : Fin n → Label} {x : Config 2 n}
    (hx : Injective x) (hx' : Injective (τ ∘ x)) (π : Equiv.Perm (Fin n))
    (h : Holds G Δ τ A r (l ∘ π) (x ∘ π)) : Holds G Δ τ A r l x := by
  have h₁ := hs.permutation n (fun i => transform (A (x i)) (l i)) (τ ∘ x) hx' π
  have h₂ := hs.permutation n l x hx π
  have h₃ := Equiv.prod_comp π fun i => r (x i) ^ (-dimension (fun _ => Δ) (l i))
  rw [Holds, ← h₁, ← h₂, ← h₃]
  exact h

/-- Covariance of every word follows from the words without currents. -/
theorem holds (hm : Motion τ A r D) (hs : IsSplit Δ Bj Bt P Q G) (hQ : StressHolds Q Δ τ A r D)
    (l : Fin n → Label) {x : Config 2 n} (hx : Injective x) (hD : ∀ i, x i ∈ D) :
    Holds G Δ τ A r l x := by
  have hi {n : ℕ} {x : Config 2 n} (hx : Injective x) (hD : ∀ i, x i ∈ D) : Injective (τ ∘ x) :=
    fun i j hij => hx (hm.injective (hD i) (hD j) hij)
  have key : ∀ m n (l : Fin n → Label), number l = m → ∀ x : Config 2 n, Injective x →
      (∀ i, x i ∈ D) → Holds G Δ τ A r l x := by
    intro m
    induction m with
    | zero => exact fun n l hl x hx hD => holds_plain hs hQ l hl hx hD (hi hx hD)
    | succ m ih =>
      intro n l hl x hx hD
      obtain ⟨i, hw⟩ : ∃ i, weight (l i) ≠ 0 := by
        by_contra hn
        push Not at hn
        exact absurd (hl.symm.trans (Finset.sum_eq_zero fun i _ => hn i)) (Nat.succ_ne_zero m)
      obtain ⟨v, hv⟩ : ∃ v, l i = axial v := by
        rcases h : l i with (a | v) | T
        · exact absurd (by rw [h]; rfl) hw
        · exact ⟨v.2, rfl⟩
        · exact absurd (by rw [h]; rfl) hw
      cases n with
      | zero => exact i.elim0
      | succ n =>
        let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
        let l' : Fin n → Label := Fin.tail (l ∘ π)
        have hl' : l ∘ π = Fin.cons (axial v) l' := by
          rw [← hv, ← Fin.cons_self_tail (l ∘ π)]
          have h₀ : (l ∘ π) 0 = l i := congrArg l (Equiv.swap_apply_left 0 i)
          rw [h₀]
        have hc : number l' = m := by
          have h₁ : number (l ∘ π) = number l := Equiv.sum_comp π fun i => weight (l i)
          rw [hl', hl, number, Fin.sum_univ_succ] at h₁
          have h₂ : 1 + number l' = m + 1 := h₁
          omega
        have hx₁ : Injective (x ∘ π) := hx.comp π.injective
        have hD₁ : ∀ i, (x ∘ π) i ∈ D := fun i => hD (π i)
        refine holds_permutation hs hx (hi hx hD) π ?_
        rw [hl']
        have h := holds_linear (Δ := Δ) (r := r) (f := axial) (i := 0) (l := Fin.cons (axial v) l')
          (A ((x ∘ π) 0)).mulVecLin (fun _ => rfl) (fun _ => rfl)
          (fun l y hy => hs.currentLinear (n + 1) l y hy 0) hx₁ (hi hx₁ hD₁) (fun c => by
            rw [Fin.update_cons_zero]
            refine holds_axial hm hs (Current.Primary.radius_axis c) l' hx₁ hD₁
              fun a b y hy hy' => ih _ _ ?_ y hy hy'
            rw [number, Fin.sum_univ_succ, Fin.sum_univ_succ]
            change 0 + (0 + number l') = m
            omega) v
        rwa [Fin.update_cons_zero] at h
  exact key _ n l rfl x hx hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant
end
