module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Decoupling
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Cube

/-! The reading of one block as a function of the spins in one cube. Pulling
back along an embedding commutes with the conditional averages,
uniform-phase-diagram/center/angle.md, lines 55–72. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)

section Pullback

variable {N : ℕ+} {i j : Fin N} (h : i ≠ j) {I Q E L : Type} [Fintype E] [Fintype L]
  {g : Q → I} (ι : L → Q)

theorem move_comp (hg : Function.Injective g) (hι : Function.Injective ι) (y : L → Circle)
    (σ : I → Spin N) : move h (g ∘ ι) y σ ∘ g = move h ι y (σ ∘ g) := by
  funext x
  by_cases hx : ∃ l, ι l = x
  · obtain ⟨l, rfl⟩ := hx
    rw [move_apply h ι hι]
    exact move_apply h (g ∘ ι) (hg.comp hι) y σ l
  · rw [move_of_notMem h ι y _ fun l he => hx ⟨l, he⟩]
    exact move_of_notMem h (g ∘ ι) y σ fun l he => hx ⟨l, hg he⟩

theorem cond_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hg : Function.Injective g) (hι : Function.Injective ι) (H : (Q → Spin N) → ℝ) (F : (Q → Spin N) → V) (σ : I → Spin N) :
    cond h (g ∘ ι) (fun σ => H (σ ∘ g)) (fun σ => F (σ ∘ g)) σ = cond h ι H F (σ ∘ g) := by
  simp only [cond, average, mass, move_comp h ι hg hι]

end Pullback

variable {N : ℕ+} {i j : Fin N} (β : ℝ) (h : i ≠ j) (m : ℕ)

/-- The exchange energy of the edges which read the interior of a cube. -/
def energy (β : ℝ) (m : ℕ) : (↥(cube m) → Spin N) → ℝ := exchange (left m) (right m) fun _ => β

def current (i j : Fin N) (β : ℝ) (m : ℕ) (a : ↥(touch m) → ℝ) : (↥(cube m) → Spin N) → ℝ :=
  flow (left m) (right m) (fun _ => β) i j a

def tension (i j : Fin N) (β : ℝ) (m : ℕ) (a : ↥(touch m) → ℝ) : (↥(cube m) → Spin N) → ℝ :=
  cost (left m) (right m) (fun _ => β) i j a

/-- The prediction of a cube function from everything except the interior angles. -/
def predict (F : (↥(cube m) → Spin N) → ℝ) : (↥(cube m) → Spin N) → ℝ :=
  cond h (site m) (energy β m) F

/-- The conditional variance of the current in one cube. -/
def spread (a : ↥(touch m) → ℝ) : (↥(cube m) → Spin N) → ℝ :=
  variance h (site m) (energy β m) (current i j β m a)

def reading (Λ : ℝ) (a : ↥(touch m) → ℝ) (σ : ↥(cube m) → Spin N) : ℝ :=
  tension i j β m a σ - min (spread β h m a σ) Λ

theorem continuous_energy : Continuous (energy (N := N) β m) := continuous_exchange _ _ _

theorem continuous_current (a : ↥(touch m) → ℝ) : Continuous (current i j β m a) :=
  continuous_flow _ _ _ _

theorem continuous_tension (a : ↥(touch m) → ℝ) : Continuous (tension i j β m a) :=
  continuous_cost _ _ _ _

theorem continuous_spread (a : ↥(touch m) → ℝ) : Continuous (spread β h m a) :=
  continuous_variance h _ (continuous_energy β m) (continuous_current β m a)

theorem continuous_reading (Λ : ℝ) (a : ↥(touch m) → ℝ) : Continuous (reading β h m Λ a) :=
  (continuous_tension β m a).sub ((continuous_spread β h m a).min continuous_const)

theorem spread_nonneg (a : ↥(touch m) → ℝ) (σ : ↥(cube m) → Spin N) : 0 ≤ spread β h m a σ :=
  variance_nonneg h _ (continuous_energy β m) (continuous_current β m a) σ

section Quotient

variable {T : Type} [AddCommGroup T] (p : Site →+ T)

/-- The sites of the cube at a position of the quotient. -/
def chart (m : ℕ) (x : T) (y : ↥(cube m)) : T := x + p y.val

variable {p} (hp : Function.Surjective p) (hm : ∀ x, p x = 0 → ∀ k, (m : ℤ) ∣ x k)

include hp hm in
theorem chart_injective (x : T) : Function.Injective (chart p m x) := fun a b he =>
  Subtype.ext (position_unique hp hm rfl a.property b.property he).1

/-- The edges outside all cubes with offset `o`. -/
def Outer (p : Site →+ T) (m : ℕ) (o : Fin 3 → ZMod m) : Type :=
  {e : T × Fin 3 // ∀ x : {t : T // residue p m t = o}, ∀ b : ↥(touch m),
    (chart p m x.val (left m b), b.val.2) ≠ e}

instance [Fintype T] (o : Fin 3 → ZMod m) : Fintype (Outer p m o) := by
  classical
  unfold Outer
  infer_instance

/-- The cubes with a fixed offset as a system of separate blocks. -/
def blocks (o : Fin 3 → ZMod m) :
    Blocks T ↥(touch m) (Outer p m o) ↥(interior m) {t : T // residue p m t = o} where
  left x := chart p m x.val ∘ left m
  right x := chart p m x.val ∘ right m
  site x := chart p m x.val ∘ site m
  frameLeft e := e.val.1
  frameRight e := target p e.val
  separate x y hn e l := by
    constructor <;> intro he
    · exact hn (Subtype.ext (position_unique hp hm (y.property.trans x.property.symm)
        (site m l).property (left m e).property he).2.symm)
    · exact hn (Subtype.ext (position_unique hp hm (y.property.trans x.property.symm)
        (site m l).property (right m e).property he).2.symm)
  frame x e l := by
    constructor <;> intro he
    · refine e.property x ⟨(l.val, e.val.2), mem_touch.mpr (Or.inl l.property)⟩ (Prod.ext he rfl)
    · have hs : l.val - unit e.val.2 + unit e.val.2 ∈ interior m := by
        rw [sub_add_cancel]
        exact l.property
      refine e.property x ⟨(l.val - unit e.val.2, e.val.2), mem_touch.mpr (Or.inr hs)⟩
        (Prod.ext ?_ rfl)
      change x.val + p (l.val - unit e.val.2) = e.val.1
      have h2 : x.val + p l.val = e.val.1 + p (unit e.val.2) := he
      rw [map_sub, ← add_sub_assoc, h2, add_sub_cancel_right]

theorem chart_right (x : T) (e : ↥(touch m)) :
    chart p m x (right m e) = target p (chart p m x (left m e), e.val.2) := by
  change x + p (e.val.1 + unit e.val.2) = x + p e.val.1 + p (unit e.val.2)
  rw [map_add, add_assoc]

/-- The block reading is the reading of the pulled back configuration. -/
theorem blocks_reading (o : Fin 3 → ZMod m) (Λ : ℝ) (a : ↥(touch m) → ℝ)
    (x : {t : T // residue p m t = o}) (σ : T → Spin N) :
    (blocks m hp hm o).reading h (fun _ => β) Λ a x σ =
      reading β h m Λ a (σ ∘ chart p m x.val) := by
  have hg := chart_injective m hp hm x.val
  have h1 := cond_comp h (site m) hg (site_injective m) (energy (N := N) β m) (current i j β m a) σ
  have h2 := cond_comp h (site m) hg (site_injective m) (energy (N := N) β m) (fun σ => (current i j β m a σ)^2) σ
  rw [reading, Blocks.reading, Blocks.fluct, spread, variance, variance, ← h1, ← h2]
  rfl

variable [Fintype T]

include hp hm

/-- Sums over all edges split into the blocks and the frame. -/
theorem sum_edges (o : Fin 3 → ZMod m) {A : Type*} [AddCommMonoid A] (f : T × Fin 3 → A) :
    (∑ e, f e) = (∑ e : Outer p m o, f e.val) +
      ∑ x : {t : T // residue p m t = o}, ∑ b : ↥(touch m),
        f (chart p m x.val (left m b), b.val.2) := by
  classical
  let g (q : {t : T // residue p m t = o} × ↥(touch m)) : T × Fin 3 :=
    (chart p m q.1.val (left m q.2), q.2.val.2)
  have hg : Function.Injective g := fun a b he => by
    obtain ⟨h1, h2⟩ := position_unique hp hm (a.1.property.trans b.1.property.symm)
      (left m a.2).property (left m b.2).property (congrArg (fun q : T × Fin 3 => q.1) he)
    have h3 : a.2.val.2 = b.2.val.2 := congrArg (fun q : T × Fin 3 => q.2) he
    exact Prod.ext (Subtype.ext h2) (Subtype.ext (Prod.ext h1 h3))
  have hs := Fintype.sum_subtype_add_sum_subtype (fun e : T × Fin 3 => ∀ q, g q ≠ e) f
  rw [← hs]
  congr 1
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => ?_) _ _ fun e => rfl
    exact Prod.forall
  · refine Eq.trans ?_ (Fintype.sum_prod_type fun q : {t : T // residue p m t = o} × ↥(touch m) =>
      f (g q))
    refine (Fintype.sum_bijective (fun q => (⟨g q, fun hn => hn q rfl⟩ :
      {e : T × Fin 3 // ¬∀ q, g q ≠ e})) ⟨fun a b he => hg (congrArg Subtype.val he), ?_⟩ _ _
        fun _ => rfl).symm
    rintro ⟨e, he⟩
    push Not at he
    obtain ⟨q, hq⟩ := he
    exact ⟨q, Subtype.ext hq⟩

theorem card_offset (hm0 : 0 < m) (o : Fin 3 → ZMod m) :
    Fintype.card {t : T // residue p m t = o} * m^3 = Fintype.card T := by
  rw [← Fintype.card_congr (tile hp hm hm0 o), Fintype.card_prod, Fintype.card_coe, card_cube]

/-- The number of frame edges per site is of the order of the inverse side length. -/
theorem card_outer (hm0 : 2 ≤ m) (o : Fin 3 → ZMod m) :
    (Fintype.card (Outer p m o) : ℝ) ≤ 18 * Fintype.card T / m := by
  have hs := sum_edges m hp hm o (fun _ => (1:ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe] at hs
  have hc := card_offset m hp hm (by omega) o
  have ht := card_touch_ge m
  set K := Fintype.card {t : T // residue p m t = o}
  have hs' : (Fintype.card T : ℝ) * 3 = Fintype.card (Outer p m o) + K * (touch m).card := by
    exact_mod_cast hs
  have hc' : (K : ℝ) * m^3 = Fintype.card T := by exact_mod_cast hc
  have ht' : 3 * ((m : ℝ) - 2)^3 ≤ (touch m).card := by
    have : ((3 * (m - 2)^3 : ℕ) : ℝ) ≤ (touch m).card := by exact_mod_cast ht
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm0, Nat.cast_ofNat, Nat.cast_ofNat] at this
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm0
  have hK : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hm3 : (0:ℝ) < m := by linarith
  rw [le_div_iff₀ hm3]
  have h1 : (K : ℝ) * (3 * ((m : ℝ) - 2)^3) ≤ K * (touch m).card := mul_le_mul_of_nonneg_left ht' hK
  have h2 : ((m:ℝ)^3 - (m-2)^3) * m ≤ 6 * m^3 := by nlinarith [sq_nonneg ((m:ℝ))]
  have h3 : (Fintype.card (Outer p m o) : ℝ) ≤ K * (3 * ((m:ℝ)^3 - (m-2)^3)) := by
    have : (K:ℝ) * (3 * ((m:ℝ)^3 - (m-2)^3)) = 3 * (K * m^3) - K * (3 * ((m:ℝ)-2)^3) := by ring
    rw [this, hc']
    linarith
  calc (Fintype.card (Outer p m o) : ℝ) * m ≤ K * (3 * ((m:ℝ)^3 - (m-2)^3)) * m :=
        mul_le_mul_of_nonneg_right h3 hm3.le
    _ = 3 * K * (((m:ℝ)^3 - (m-2)^3) * m) := by ring
    _ ≤ 3 * K * (6 * m^3) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 18 * (K * m^3) := by ring
    _ = 18 * Fintype.card T := by rw [hc']

end Quotient

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
