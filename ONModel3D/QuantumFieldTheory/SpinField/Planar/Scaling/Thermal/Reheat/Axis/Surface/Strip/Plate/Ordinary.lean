module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Total
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Ordinary
import Mathlib.Tactic.Linarith

/-! # Analytic time sampling for a single moving ordinary event -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Event Gaps Bounded second_cut total advance negate_samples)
open scoped Matrix.Norms.L2Operator

/-- A single ordinary event moves in a free time gap. The other events
are contained together in the complementary open plate. -/
theorem Budget.ordinary {β : Length.Band} {n r N G : ℕ} {T m b : ℕ+} {a M q : ℝ} {I : Type*}
    [Fintype I] [DecidableEq I] (hp : Budget β n r T m b a M) (hg : Gaps N 2 r G G q)
    (hlen : 4*G ≤ T.val) (E : I → Event n) (i : I) (neg : Bool)
    (hinj : ∀ j, Set.InjOn ((E j).pose.reduce m b) ↑(E j).probe.region)
    (hsep : ∀ j k, j ≠ k → ((E j).time : ZMod T.val) = (E k).time →
      Disjoint ((E j).probe.region.image ((E j).pose.reduce m b))
        ((E k).probe.region.image ((E k).pose.reduce m b)))
    (hd : ∀ j, j ≠ i → let u := (E j).time-(E i).time; 2*(G : ℤ) ≤ |u| ∧ |u|+2*G ≤ T.val) :
    Samples N (Real.exp M) q (fun j : ℤ => average β T m b Finset.univ
      (fun k => if k=i then (E k).move (if neg then -2*j else 2*j) 0 0 else E k)) := by
  have hG : 0 < G := by
    obtain ⟨R,hR,_,hRG,_⟩ := hg.room
    have hr : (0 : ℝ) < r := Nat.cast_pos.mpr hg.positive
    have he : 0 < (G : ℝ) := by
      norm_num at hRG
      linarith only [hr,hR,hRG]
    exact_mod_cast he
  let K := Strip.Flat.layer β n m b
  let p := (m.val : ℝ)*(b.val*a)
  let t := (E i).time
  let k := T.val-2*G-1
  let f (x : ZMod T.val → Flat.Layer n m b) := value β (E i) x
  let g (x : ZMod T.val → Flat.Layer n m b) := ∏ j ∈ Finset.univ.erase i, value β (E j) x
  have h₁ : Bounded K p t 1 f := by
    have htime (j : I) (hj : j ∈ ({i} : Finset I)) :
        ∃ u : ℕ, u < 1 ∧ ((E j).time : ZMod T.val) = (t : ZMod T.val)+u := by
      obtain rfl : j = i := Finset.mem_singleton.mp hj
      exact ⟨0, by decide, by simp [t]⟩
    have he := ordinary_bound β ({i} : Finset I) E t 1 htime
      (fun j _ => hinj j) (fun j _ l _ hjl ht => hsep j l hjl ht) hp.time_norm
    simpa only [Finset.prod_singleton, K, p, f] using he
  have h₂ : Bounded K p (t+1+G) k g := by
    refine ordinary_bound β (Finset.univ.erase i) E (t+1+G) k (fun j hj => ?_)
      (fun j _ => hinj j) (fun j _ l _ hjl ht => hsep j l hjl ht) hp.time_norm
    exact second_cut hG hlen t (E j).time (hd j (Finset.ne_of_mem_erase hj))
  have hlen' : G+1+G+k = T.val := by dsimp only [k]; omega
  have hpos : Samples N (Real.exp M) q (fun j : ℤ => average β T m b Finset.univ
      (fun l => if l=i then (E l).move (2*j) 0 0 else E l)) := by
    refine hg.ordinary (P := reference β T m b) (Strip.Cycle.layer_ne_zero β n m b)
      (Strip.Flat.layer_pos β n m b) hp.time_trace h₁ h₂ hlen' hp.time_cost ?_
    intro j _
    rw [average]
    apply congrArg ((Real.exp (-reference β T m b) : ℂ) * ·)
    apply congrArg (total K)
    funext x
    let F (l : I) := value β (if l=i then (E l).move (2*j) 0 0 else E l) x
    change (∏ l, F l) = (f (advance (2*j) x)) * g x
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)]
    apply congrArg₂ (·*·)
    · simp [F, f, value_advance]
    · exact Finset.prod_congr rfl fun l hl => by
        simp [F, Finset.ne_of_mem_erase hl]
  cases neg
  · simpa using hpos
  · simpa [mul_neg, neg_mul] using negate_samples hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
