module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Invariance
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Stiffness
import Mathlib.Tactic.Abel

/-! Slowly varying tables on the first two lattice directions. Their
curvature is at most the stiffness times the square of the table, up to
translation differences. The mixed term is controlled by one translation
which nearly preserves the first part and nearly reverses the second,
center/frequency.md, lines 56–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- The mean square of the differences in two directions up to `q` steps. -/
def variation (r s : Fin 3) (q : ℕ) (f : Site →₀ ℝ) : ℝ :=
  ∑ h ∈ Finset.range q, (energy (move (Pi.single r ((h+1 : ℕ) : ℤ)) f - f) +
    energy (move (Pi.single s ((h+1 : ℕ) : ℤ)) f - f))

theorem mapDomain_sub {X Y : Type*} (g : X → Y) (f h : X →₀ ℝ) :
    (f - h).mapDomain g = f.mapDomain g - h.mapDomain g :=
  map_sub (Finsupp.mapDomain.addMonoidHom g) f h

theorem push_move {T : Type} [AddCommGroup T] (p : Site →+ T) (y : Site) (f : Site →₀ ℝ) (t : T) :
    (move y f).mapDomain p t = f.mapDomain p (t + p y) := by
  have h : (move y f).mapDomain p = (f.mapDomain p).mapDomain fun u => u - p y := by
    rw [move,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
    congr 1
    funext x
    exact map_sub p x y
  have hi : Function.Injective fun u : T => u - p y := sub_left_injective
  have h2 := Finsupp.mapDomain_apply_of_injective hi (f.mapDomain p) (t + p y)
  rw [h]
  rwa [add_sub_cancel_right] at h2

theorem roughness_push {n M : ℕ} [NeZero n] [NeZero M] {q : ℕ} {f : Site →₀ ℝ}
    (h : ∀ k ∈ Finset.range q, ∀ r : Fin 3, Set.InjOn (prismMap n M)
      ((move (Pi.single r ((k+1 : ℕ) : ℤ)) f - f).support : Set Site)) :
    roughness q (f.mapDomain (prismMap n M)) = variation 1 2 q f := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : (prismMap n M) (Pi.single 1 ((k+1 : ℕ) : ℤ)) = (0,((k+1 : ℕ) : ZMod M),0) := by
    simp [prismMap]
  have h2 : (prismMap n M) (Pi.single 2 ((k+1 : ℕ) : ℤ)) = (0,0,((k+1 : ℕ) : ZMod M)) := by
    simp [prismMap]
  rw [← energy_push (h k hk 1),← energy_push (h k hk 2)]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [mapDomain_sub,Finsupp.sub_apply,push_move,h1]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [mapDomain_sub,Finsupp.sub_apply,push_move,h2]

theorem push_lift {n M : ℕ} (f : Site →₀ ℝ) :
    push (prismMap n M) (lift 0 f) = timeTable (f.mapDomain (prismMap n M)) := by
  have h : (lift 0 f).mapDomain (fun e : Site × Fin 3 => (prismMap n M e.1,e.2)) =
      (f.mapDomain (prismMap n M)).mapDomain fun x => (x,(0 : Fin 3)) := by
    rw [lift,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
    rfl
  funext ⟨x,k⟩
  have hi : Function.Injective fun x : Prism n M => (x,(0 : Fin 3)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [push,h,timeTable]
  split_ifs with hk
  · obtain rfl : k = 0 := hk
    exact Finsupp.mapDomain_apply_of_injective hi _ x
  · exact Finsupp.mapDomain_of_notMem_range _ (x,k) fun ⟨y,hy⟩ => hk (congrArg Prod.snd hy).symm

theorem time_bound (hn : Nonnegative β i j) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (h : i ≠ j) {q : ℕ} (hq : 2 ≤ q) (f : Site →₀ ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z : ℕ × ℕ in atTop,
      form β i j (lift 0 f) (lift 0 f) ≤
        stiffness β i j (side z.1) (side z.2) q * energy f + β * (variation 1 2 q f / q) + ε := by
  have hdiv : ∀ᶠ z : ℕ × ℕ in atTop, 2 * q ∣ side z.2 := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd.eventually (dvd_side (by omega))
  have hs : ∀ᶠ z : ℕ × ℕ in atTop, ∀ k ∈ Finset.range q, ∀ r : Fin 3,
      Set.InjOn (sideMap z) ((move (Pi.single r ((k+1 : ℕ) : ℤ)) f - f).support : Set Site) :=
    (Finset.eventually_all _).mpr fun k _ => eventually_all.mpr fun r => injOn_sideMap _
  have hl := (tendsto_curvature hβ hz (i := i) (j := j) (lift 0 f)).eventually
    (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [hdiv,hs,injOn_sideMap f.support,hl] with z h1 h2 h3 h4
  have hb := stiffness_bound (n := side z.1) (M := side z.2) hβ.le h (Nat.dvd_mul_right 2 _) hq h1
    (hn z _) (f.mapDomain (sideMap z))
  rw [energy_push h3,roughness_push h2,← push_lift] at hb
  rw [form_self]
  linarith only [hb,h4]

theorem move_turn (y : Site) (f : Site →₀ ℝ) :
    move y (f.mapDomain turnSite) = (move (turnSite y) f).mapDomain turnSite := by
  rw [move,move,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
  congr 1
  funext x
  change turnSite x - y = turnSite (x - turnSite y)
  rw [sub_eq_add_neg,sub_eq_add_neg,turnSite_add]
  congr 1
  funext k
  simp [turnSite]

theorem turnSite_step (r : Fin 3) (c : ℤ) :
    turnSite (Pi.single r c) = Pi.single (Equiv.swap 0 1 r) c := by
  funext l
  simp only [turnSite,Function.comp_apply,Pi.single_apply]
  exact if_congr ⟨fun h => by rw [← h,Equiv.swap_apply_self],
    fun h => by rw [h,Equiv.swap_apply_self]⟩ rfl rfl

theorem variation_turn (q : ℕ) (f : Site →₀ ℝ) :
    variation 1 2 q (f.mapDomain turnSite) = variation 0 2 q f := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h (y : Site) : energy (move y (f.mapDomain turnSite) - f.mapDomain turnSite) =
      energy (move (turnSite y) f - f) := by
    rw [move_turn,← mapDomain_sub,energy_map turnSite_involutive.injective]
  rw [h,h,turnSite_step,turnSite_step,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]

theorem side_bound (hn : Nonnegative β i j) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (h : i ≠ j) {q : ℕ} (hq : 2 ≤ q) (f : Site →₀ ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z : ℕ × ℕ in atTop,
      form β i j (lift 1 f) (lift 1 f) ≤
        stiffness β i j (side z.1) (side z.2) q * energy f + β * (variation 0 2 q f / q) + ε := by
  have hb := time_bound hn hβ hz h hq (f.mapDomain turnSite) hε
  rwa [energy_map turnSite_involutive.injective,variation_turn,← form_turn hβ hz] at hb

/-- The square root of the energy. -/
def size {X : Type*} (f : X →₀ ℝ) : ℝ := Real.sqrt (energy f)

theorem lift_sub (k : Fin 3) (f g : Site →₀ ℝ) : lift k (f - g) = lift k f - lift k g :=
  mapDomain_sub _ f g

/-- The mixed term is small when a translation nearly preserves one table and
nearly reverses the other. -/
theorem abs_mixed_le (hn : Nonnegative β i j) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (h : i ≠ j) (y : Site) (f g : Site →₀ ℝ) :
    2 * |form β i j (lift 0 f) (lift 1 g)| ≤ β * (size f * size (move y g + g) +
      size (move y f - f) * size g + size (move y f - f) * size (move y g + g)) := by
  let B := form β i j
  let a := lift 0 f
  let b := lift 1 g
  let r := lift 0 (move y f - f)
  let s := lift 1 (move y g + g)
  have hm : B (a + r) (s - b) = B a b := by
    have h1 : a + r = lift 0 (move y f) := by
      change lift 0 f + lift 0 (move y f - f) = _
      rw [lift_sub]
      abel
    have h2 : s - b = lift 1 (move y g) := by
      change lift 1 (move y g + g) - lift 1 g = _
      rw [lift_add]
      abel
    rw [h1,h2]
    exact form_move y 0 1 f g
  have he : 2 * B a b = B a s - B r b + B r s := by
    rw [map_add,LinearMap.add_apply,map_sub,map_sub] at hm
    linarith only [hm]
  have ha (u v : Table) := hn.abs_form_le hβ hz h u v
  have h1 := ha a s
  have h2 := ha r b
  have h3 := ha r s
  rw [energy_lift,energy_lift] at h1 h2 h3
  have ht : |2 * B a b| ≤ |B a s| + |B r b| + |B r s| := by
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  rw [abs_mul,abs_two] at ht
  refine ht.trans ((add_le_add (add_le_add h1 h2) h3).trans_eq ?_)
  unfold size
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
