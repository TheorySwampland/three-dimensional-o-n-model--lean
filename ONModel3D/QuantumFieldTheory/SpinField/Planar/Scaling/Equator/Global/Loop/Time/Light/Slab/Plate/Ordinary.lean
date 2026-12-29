module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Analytic time sampling for a single moving ordinary event -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open scoped Matrix.Norms.L2Operator

private theorem second_cut {T G : ℕ} (hG : 0 < G) (hlen : 4*G ≤ T)
    (s t : ℤ) (hd : 2*(G : ℤ) ≤ |t-s| ∧ |t-s|+2*G ≤ T) :
    ∃ k : ℕ, k < T-2*G-1 ∧ (t : ZMod T) = (↑(s+1+G) : ZMod T)+k := by
  let u := t-s
  let v := if 0 ≤ u then u else u+(T : ℤ)
  have hv : 2*(G : ℤ) ≤ v ∧ v+2*G ≤ T := by
    change 2*(G : ℤ) ≤ |u| ∧ |u|+2*G ≤ T at hd
    by_cases hu : 0 ≤ u
    · simpa [v, hu, abs_of_nonneg hu] using hd
    · simp only [v, hu, ite_false]
      rw [abs_of_nonpos (le_of_not_ge hu)] at hd
      omega
  let k := (v-1-G).toNat
  have hk : (k : ℤ) = v-1-G := Int.toNat_of_nonneg (by omega)
  refine ⟨k,by omega,?_⟩
  have hmod : (v : ZMod T) = (u : ZMod T) := by
    by_cases hu : 0 ≤ u
    · simp [v, hu]
    · simp [v, hu, Int.cast_add]
  have hkz : (k : ZMod T) = (↑(v-1-G) : ZMod T) := by rw [← hk, Int.cast_natCast]
  rw [hkz, ← Int.cast_add,
    show s+1+G+(v-1-G) = s+v by ring, Int.cast_add, hmod]
  simp only [u, Int.cast_sub]
  abel

/-- A single ordinary event moves in a free time gap. The other events
are contained together in the complementary open plate. -/
theorem Budget.ordinary {n r N G : ℕ} {T m b : ℕ+} {a M q : ℝ} {I : Type*}
    [Fintype I] [DecidableEq I] (hp : Budget n r T m b a M) (hg : Gaps N 2 r G G q)
    (hlen : 4*G ≤ T.val) (E : I → Event n) (i : I) (neg : Bool)
    (hinj : ∀ j, Set.InjOn ((E j).pose.reduce m b) ↑(E j).probe.region)
    (hsep : ∀ j k, j ≠ k → ((E j).time : ZMod T.val) = (E k).time →
      Disjoint ((E j).probe.region.image ((E j).pose.reduce m b))
        ((E k).probe.region.image ((E k).pose.reduce m b)))
    (hd : ∀ j, j ≠ i → let u := (E j).time-(E i).time; 2*(G : ℤ) ≤ |u| ∧ |u|+2*G ≤ T.val) :
    Samples N (Real.exp M) q (fun j : ℤ => average T m b Finset.univ
      (fun k => if k=i then (E k).move (if neg then -2*j else 2*j) 0 0 else E k)) := by
  have hG : 0 < G := by
    obtain ⟨R,hR,_,hRG,_⟩ := hg.room
    have hr : (0 : ℝ) < r := Nat.cast_pos.mpr hg.positive
    have he : 0 < (G : ℝ) := by
      norm_num at hRG
      linarith only [hr,hR,hRG]
    exact_mod_cast he
  let K := Flat.layer n m b
  let p := (m.val : ℝ)*(b.val*a)
  let t := (E i).time
  let k := T.val-2*G-1
  let f (x : ZMod T.val → Flat.Layer n m b) := (E i).value x
  let g (x : ZMod T.val → Flat.Layer n m b) := ∏ j ∈ Finset.univ.erase i, (E j).value x
  have h₁ : Bounded K p t 1 f := by
    have htime (j : I) (hj : j ∈ ({i} : Finset I)) :
        ∃ u : ℕ, u < 1 ∧ ((E j).time : ZMod T.val) = (t : ZMod T.val)+u := by
      obtain rfl : j = i := Finset.mem_singleton.mp hj
      exact ⟨0, by decide, by simp [t]⟩
    have he := Event.ordinary_bound ({i} : Finset I) E t 1 htime
      (fun j _ => hinj j) (fun j _ l _ hjl ht => hsep j l hjl ht) hp.time_norm
    simpa only [Finset.prod_singleton, K, p, f] using he
  have h₂ : Bounded K p (t+1+G) k g := by
    refine Event.ordinary_bound (Finset.univ.erase i) E (t+1+G) k (fun j hj => ?_)
      (fun j _ => hinj j) (fun j _ l _ hjl ht => hsep j l hjl ht) hp.time_norm
    exact second_cut hG hlen t (E j).time (hd j (Finset.ne_of_mem_erase hj))
  have hlen' : G+1+G+k = T.val := by dsimp only [k]; omega
  have hpos : Samples N (Real.exp M) q (fun j : ℤ => average T m b Finset.univ
      (fun l => if l=i then (E l).move (2*j) 0 0 else E l)) := by
    refine hg.ordinary (P := reference T m b) Angular.layer_entry_ne_zero
      (Flat.layer_pos n m b) hp.time_trace h₁ h₂ hlen' hp.time_cost ?_
    intro j _
    rw [average]
    apply congrArg ((Real.exp (-reference T m b) : ℂ) * ·)
    apply congrArg (total K)
    funext x
    let F (l : I) := (if l=i then (E l).move (2*j) 0 0 else E l).value x
    change (∏ l, F l) = (f (advance (2*j) x)) * g x
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)]
    apply congrArg₂ (·*·)
    · simp [F, f, Event.value_advance]
    · exact Finset.prod_congr rfl fun l hl => by
        simp [F, Finset.ne_of_mem_erase hl]
  cases neg
  · simpa using hpos
  · simpa [mul_neg, neg_mul] using negate_samples hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
