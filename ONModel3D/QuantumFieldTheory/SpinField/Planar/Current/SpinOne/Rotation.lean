module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Charge

/-!
# Flux and rotation of an arbitrary mixed word

Both sides of the charge identity are linear in each polarization and do
not depend on the order of the insertions. It is enough to know the
identity for one spanning set of labels and one order.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress.Geometry
open scoped Topology ContDiff

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Label} {x : Config 2 n} {c u : Point 2}
  {r : ℝ}

/-- The sum of the rotated insertions inside the sphere. -/
def enclosed (G : Mixed) (l : Fin n → Label) (x : Config 2 n) (c : Point 2) (r : ℝ) : ℝ :=
  ∑ i, if radius (x i - c) < r then G n (Function.update l i (vary (l i))) x else 0

/-- The charge identity for one word at one configuration. -/
def Charged (G : Mixed) (l : Fin n → Label) (x : Config 2 n) : Prop :=
  ∀ c r, Avoids x c r → ballFlux G l x c r = enclosed G l x c r

/-- Linearity of both polarization slots at distinct positions. -/
structure SlotLinear (G : Mixed) : Prop where
  spin : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i,
    IsLinearMap ℝ fun v : SpinVector => G n (Function.update l i (.inl v)) x
  current : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i,
    IsLinearMap ℝ fun v : Point 2 => G n (Function.update l i (.inr ((), v))) x

theorem slotLinear_of_conformal (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hl : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i,
      IsLinearMap ℝ fun v : SpinVector => G n (Function.update l i (.inl v)) x) :
    SlotLinear G where
  spin := hl
  current n l x hx i := by
    have h := (hc.conserved n l x hx i ()).1
    simpa only [Function.update_eq_self] using h

theorem Avoids.cons_injective (h : Avoids x c r) (hx : Function.Injective x)
    (hu : radius (u - c) = r) : Function.Injective (Fin.cons u x : Config 2 (n + 1)) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => h.off k (hk ▸ hu), hx⟩

/-- Points of the sphere obtained by radial projection. -/
theorem projected (hr : 0 < r) {q : Point 2} (hq : q ≠ 0) :
    radius (c + r • ((radius q)⁻¹ • q) - c) = r := by
  have h := radius_pos hq
  rw [add_sub_cancel_left, radius_smul hr.le, radius_smul (inv_pos.mpr h).le,
    inv_mul_cancel₀ h.ne', mul_one]

/-- At the center of the ball the normal vanishes. -/
theorem density_congr {m : ℕ} {l' : Fin m → Label} {x' : Config 2 m} (hr : 0 < r)
    (h : ∀ i (u : Point 2), radius (u - c) = r →
      G (n + 1) (Fin.cons (vector i) l) (Fin.cons u x) =
        G (m + 1) (Fin.cons (vector i) l') (Fin.cons u x')) (q : Point 2) :
    density G l x c r q = density G l' x' c r q := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hq : q = 0
  · subst hq
    simp
  · rw [h i _ (projected hr hq)]

section Linear

variable {E ι : Type} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- The identity passes to linear combinations in one slot. -/
theorem Charged.combine (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hx : Function.Injective x) (P : E → Label)
    (hP : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i,
      IsLinearMap ℝ fun v : E => G n (Function.update l i (P v)) x)
    (R : E →ₗ[ℝ] E) (hR : ∀ v, vary (P v) = P (R v)) (i : Fin n) (a : ι → ℝ) (b : ι → E)
    (h : ∀ j, Charged G (Function.update l i (P (b j))) x) :
    Charged G (Function.update l i (P (∑ j, a j • b j))) x := by
  intro c r hs
  have hsum {m : ℕ} (k : Fin m) (l : Fin m → Label) (y : Config 2 m)
      (hy : Function.Injective y) (T : E →ₗ[ℝ] E) :
      G m (Function.update l k (P (T (∑ j, a j • b j)))) y =
        ∑ j, a j * G m (Function.update l k (P (T (b j)))) y := by
    let F := (IsLinearMap.mk' _ (hP m l y hy k)).comp T
    change F (∑ j, a j • b j) = ∑ j, a j * F (b j)
    simp only [map_sum, map_smul, smul_eq_mul]
  have hflux : ballFlux G (Function.update l i (P (∑ j, a j • b j))) x c r =
      ∑ j, a j * ballFlux G (Function.update l i (P (b j))) x c r := by
    have he (q : Point 2) : density G (Function.update l i (P (∑ j, a j • b j))) x c r q =
        ∑ j, a j * density G (Function.update l i (P (b j))) x c r q := by
      simp only [density, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hq : q = 0
      · subst hq
        simp
      · have hi := hs.cons_injective hx (projected (c := c) hs.positive hq)
        have hs' := hsum i.succ (Fin.cons (vector d) l) _ hi LinearMap.id
        simp only [LinearMap.id_coe, id_eq, ← Fin.cons_update] at hs'
        rw [hs', Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    simp only [ballFlux, he]
    rw [integral_finsetSum _ fun j _ => (density_integrable hg hx hs _).const_mul (a j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    ring
  have hrot : enclosed G (Function.update l i (P (∑ j, a j • b j))) x c r =
      ∑ j, a j * enclosed G (Function.update l i (P (b j))) x c r := by
    simp only [enclosed, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, Function.update_idem, hR]
        exact hsum k l x hx R
      · have hc (v : E) : Function.update (Function.update l i (P v)) k (vary (l k)) =
            Function.update (Function.update l k (vary (l k))) i (P v) :=
          Function.update_comm (Ne.symm hki) _ _ _
        simp only [Function.update_of_ne hki, hc]
        exact hsum i _ x hx LinearMap.id
    · simp
  rw [hflux, hrot]
  exact Finset.sum_congr rfl fun j _ => by rw [h j c r hs]

end Linear

/-- Reordering the later insertions. -/
theorem tail_perm (hp : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (a : Label) (hx : Function.Injective (Fin.cons u x : Config 2 (n + 1)))
    (π : Equiv.Perm (Fin n)) :
    G (n + 1) (Fin.cons a (l ∘ π)) (Fin.cons u (x ∘ π)) =
      G (n + 1) (Fin.cons a l) (Fin.cons u x) := by
  have he {α : Type} (b : α) (f : Fin n → α) :
      (Fin.cons b (f ∘ π) : Fin (n + 1) → α) =
        (Fin.cons b f : Fin (n + 1) → α) ∘ Equiv.Perm.decomposeFin.symm (0, π) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp
  rw [he, he]
  exact hp _ _ _ hx _

theorem Charged.permute (hp : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hx : Function.Injective x) (π : Equiv.Perm (Fin n)) (h : Charged G (l ∘ π) (x ∘ π)) :
    Charged G l x := by
  intro c r hs
  have hs' : Avoids (x ∘ π) c r := ⟨hs.positive, fun k => hs.off (π k)⟩
  have hf : ballFlux G (l ∘ π) (x ∘ π) c r = ballFlux G l x c r := by
    unfold ballFlux
    congr 1
    refine integral_congr_ae (.of_forall fun q => ?_)
    exact density_congr hs.positive (fun i u hu => tail_perm hp _
      (hs.cons_injective hx hu) π) q
  have he : enclosed G (l ∘ π) (x ∘ π) c r = enclosed G l x c r := by
    unfold enclosed
    refine Eq.trans ?_ (Equiv.sum_comp π fun i =>
      if radius (x i - c) < r then G n (Function.update l i (vary (l i))) x else 0)
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : Function.update (l ∘ π) i (vary ((l ∘ π) i)) =
        Function.update l (π i) (vary (l (π i))) ∘ π :=
      (Function.update_comp_eq_of_injective l π.injective i _).symm
    rw [hu, hp _ _ _ hx π]
    rfl
  rw [← hf, h c r hs', he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
