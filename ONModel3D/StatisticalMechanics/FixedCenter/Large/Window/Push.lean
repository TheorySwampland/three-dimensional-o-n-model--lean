module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Drift

/-! Translates of finitely many local readings as waves on a finite quotient.
The mean of a translate is a local mean of the periodic field state,
uniform-phase-diagram/center/smooth.md, lines 18–28. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)
open Response (tilt)

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] {D : Type*} [Fintype D]

namespace Wave

/-- The wave read through a map of sites. -/
def push (f : D → T) (w : Wave (D × Fin 2)) : Wave (T × Fin 2) :=
  { w with freq := fun m x => ∑ d, if f d = x.1 then w.freq m (d, x.2) else 0 }

theorem sum_push (f : D → T) (g : D × Fin 2 → ℝ) (u : T × Fin 2 → ℝ) :
    ∑ x : T × Fin 2, (∑ d, if f d = x.1 then g (d, x.2) else 0) * u x =
      ∑ y : D × Fin 2, g y * u (f y.1, y.2) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (f d), ite_eq_left (Finset.mem_univ _)]

theorem push_value (f : D → T) (w : Wave (D × Fin 2)) (u : T × Fin 2 → ℝ) :
    (w.push f).value u = w.value fun y => u (f y.1, y.2) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (w.push f).angle m u = w.angle m fun y => u (f y.1, y.2) :=
    congrArg (· + w.phase m) (sum_push f (w.freq m) u)
  rw [h]
  rfl

theorem push_smooth {f : D → T} (hf : Function.Injective f) (w : Wave (D × Fin 2)) (r : ℝ)
    (u : T × Fin 2 → ℝ) : ((w.push f).smooth fun _ => r).value u =
      (w.smooth fun _ => r).value fun y => u (f y.1, y.2) := by
  rw [← push_value]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 (x : T × Fin 2) : (w.push f).freq m x ^ 2 =
      ∑ d, if f d = x.1 then w.freq m (d, x.2) ^ 2 else 0 := by
    change (∑ d, if f d = x.1 then w.freq m (d, x.2) else 0) ^ 2 = _
    by_cases hx : ∃ d, f d = x.1
    · obtain ⟨d, hd⟩ := hx
      have h0 (e : D) (he : e ≠ d) : ¬ f e = x.1 := fun h => he (hf (h.trans hd.symm))
      rw [Finset.sum_eq_single d (fun e _ he => by rw [ite_eq_right (h0 e he)]) (by simp),
        Finset.sum_eq_single d (fun e _ he => by rw [ite_eq_right (h0 e he)]) (by simp)]
      simp only [hd, ite_true]
    · have h0 (e : D) : ¬ f e = x.1 := fun h => hx ⟨e, h⟩
      simp only [h0, ite_false, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  have h : (w.push f).spread (fun _ => r) m = w.spread (fun _ => r) m := by
    simp only [spread, mul_pow, h1]
    have := sum_push f (fun y => w.freq m y ^ 2) (fun _ => r^2)
    simp only [mul_comm _ (r^2)] at this
    exact this
  change w.coeff m * Real.exp (-(w.push f).spread (fun _ => r) m / 2) * _ =
    w.coeff m * Real.exp (-w.spread (fun _ => r) m / 2) * _
  rw [h]
  rfl

omit [Fintype T] in
theorem push_supported (f : D → T) (w : Wave (D × Fin 2)) :
    (w.push f).Supported (Finset.univ.image f) := fun _ x hx =>
  Finset.sum_eq_zero fun d _ => ite_eq_right fun h : f d = x.1 =>
    hx (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ d))

end Wave

variable [AddCommGroup T] {β : ℝ} {p : Site →+ T} {i j e : Fin N}

/-- The plane coordinates of a lattice configuration over a finite set. -/
def localPlane (i j : Fin N) (S : Finset Site) (σ : SpinConfiguration N) (y : S × Fin 2) : ℝ :=
  (σ y.1).val (axis i j y.2)

theorem continuous_localPlane (i j : Fin N) (S : Finset Site) :
    Continuous (localPlane (N := N) i j S) :=
  continuous_pi fun y => (EuclideanSpace.proj _).continuous.comp (continuous_spin N y.1)

/-- The window at a position of the quotient. -/
def place (p : Site →+ T) (S : Finset Site) (x : T) (d : S) : T := x + p d

omit [DecidableEq T] in
/-- The mean of a translated local reading. -/
theorem mean_place (S : Finset Site) {f : (S × Fin 2 → ℝ) → ℝ} (hf : Continuous f) (x : T)
    (s : ℝ) : mean (tilt β p e s) (fun σ => f fun y => plane i j σ (place p S x y.1, y.2)) =
      ∫ σ, f (localPlane i j S σ) ∂(fieldState β p e s).toMeasure := by
  have hc : Continuous fun σ : T → Spin N => f fun y => plane i j σ (place p S 0 y.1, y.2) :=
    hf.comp (continuous_pi fun y => continuous_coord (place p S 0 y.1) (axis i j y.2))
  have h := Response.mean_shift β p e s hc x
  have he (σ : T → Spin N) : (fun y : S × Fin 2 => plane i j (torusShift x σ) (place p S 0 y.1, y.2)) =
      fun y => plane i j σ (place p S x y.1, y.2) := by
    funext y
    simp only [plane, place, torusShift, zero_add]
  simp only [he] at h
  have hl : Continuous fun σ : SpinConfiguration N => f (localPlane i j S σ) :=
    hf.comp (continuous_localPlane i j S)
  rw [h, fieldState, integral_periodLaw p _ hl,
    Response.integral_fieldLaw_eq_mean]
  congr 1
  funext σ
  congr 1
  funext y
  simp [plane, place, localPlane, extendPeriod]

/-- Disjoint translates of one finite set. -/
def Separated (p : Site →+ T) (S : Finset Site) (Q : Finset T) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ d d' : S, place p S x d ≠ place p S y d'

omit [Fintype T] [DecidableEq T] in
theorem place_injective {S : Finset Site} (hp : Set.InjOn p (S : Set Site)) (x : T) :
    Function.Injective (place p S x) := fun d d' h =>
  Subtype.ext (hp d.property d'.property (add_left_cancel h))

theorem windows_place {Θ : Type} {S : Finset Site} {Q : Finset T} (hQ : Separated p S Q)
    (τ : T → Θ) (ω : Θ → Wave (S × Fin 2)) {A : ℝ} (hA : ∀ θ u, |(ω θ).value u| ≤ A) :
    Windows Q (fun x => Finset.univ.image (place p S x)) (fun x => (ω (τ x)).push (place p S x))
      S.card A where
  disjoint x hx y hy hxy := Finset.disjoint_left.mpr fun t h1 h2 => by
    obtain ⟨d, -, hd⟩ := Finset.mem_image.mp h1
    obtain ⟨d', -, hd'⟩ := Finset.mem_image.mp h2
    exact hQ x hx y hy hxy d d' (hd.trans hd'.symm)
  card_le x _ := Finset.card_image_le.trans_eq (by simp)
  supported x _ := Wave.push_supported _ _
  bound x _ u := by rw [Wave.push_value]; exact hA _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
