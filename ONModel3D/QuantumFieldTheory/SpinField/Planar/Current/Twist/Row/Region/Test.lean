module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Finite

/-! Uniform local tests on a torus. The field can live on any
subset disjoint from the intact neighborhood. Only this enlargement
of the initial field family is needed under recentering. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open Scaling.Thermal.Length
open Current.Field (rotor)
open Critical (mem_box_norm)
open Bridge (response)
open Weak (ghost level erase)
open Weak.Choose (At)

variable {P : Side} {s t L l : ℕ} {o y : Cube P} {z : Site} {K h : ℝ}
    {S : Finset (Cube P)} {q r : Option (Cube P) → ℝ} {hh : 0 ≤ h}

def Uniform (P : Side) (K : ℝ) (l t : ℕ) : Prop :=
  ∀ o : Cube P, ∀ S : Finset (Cube P), Disjoint S (ball (l*t) o) →
    ∀ q, Fresh (ball (l*t) o) q → ∀ y ∉ ball (l*t) o,
      Source.Field (graph P) q y S (fun i => i ∈ ball t o)
        (fun i => i ∈ ball (3*t) o) (level betaChi t)
        (K * Jump.mean (graph P) q (place o) (box (3*t)) y)

theorem tests {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hl : 4 ≤ l) (hK : 0 < K) (ht : ∀ t, 1 ≤ t → ∀ᶠ P : Side in atTop, Uniform P K l t) :
    Tests ν := by
  rw [free_unique hν free_at_chi]
  refine ⟨l,by omega,K,hK,fun t hs => ?_⟩
  filter_upwards [ht t hs,Susceptibility.Kernel.tendsto_side.eventually
    (eventually_gt_atTop (2*(3*t)))] with P h₀ hP
  dsimp only
  rintro o y _ ⟨i,hi,he⟩ q hq
  have h₁ : y ∉ ball (l*t) o := by
    intro h
    apply hi
    have h₂ := jump_radius (show (0:ℝ) ≤ 0 from le_rfl) i y he
    rw [radius_swap] at h₂
    have h₃ := radius_tri i y o
    have h₄ := mem_ball.mp h
    rw [mem_ball,add_mul,one_mul]
    omega
  have h₂ : Fresh (ball (l*t) o) q :=
    ⟨hq.1,hq.2.1,fun i h => hq.2.2 _ (ball_mono o (Nat.mul_le_mul_right _ (Nat.le_succ l)) h)⟩
  have h₃ := h₀ o _ (disjoint_compl_left) q h₂ y h₁
  rw [mean_ball hP] at h₃
  exact h₃

theorem recenter (hp : 2*(4*s) < P.val) (hs : L*t ≤ s) (hz : z ∈ box (2*s))
    (hq : Fresh (ball (4*s) o) (q ∘ some))
    (ha : At (ghost (graph P) S hh) (erase*q) none
      (Weak.target (position o) z (L*t)) (some y) r) :
    Fresh (ball (L*t) (place o z)) (r ∘ some) := by
  have h₀ : ∀ i, r (some i) ≤ q (some i) :=
    fun i => by simpa [erase] using ha.entered.decrease (some i)
  refine ⟨fun i => ha.entered.nonnegative (some i),fun i => (h₀ i).trans (hq.2.1 i),?_⟩
  intro i hi
  have h₁ := (shifted_ball (by omega : 2*(2*s+L*t) < P.val) hz).mp hi
  have h₂ : i ∈ ball (4*s) o := by
    rw [mem_iff,mem_box_norm]
    exact (norm_le_norm_sub_add (position o i) z).trans
      ((add_le_add (mem_box_norm.mp h₁) (mem_box_norm.mp hz)).trans
        (by exact_mod_cast (show L*t+2*s ≤ 4*s by omega)))
  have h₃ := ha.entered.intact (some i) h₁
  have h₄ : q (some i) = 1 := hq.2.2 _ h₂
  simpa [erase,h₄] using h₃

theorem tile_mean (o : Cube P) (q : Cube P → ℝ) (y : Cube P) (z : Site) (t : ℕ) :
    Jump.mean (graph P) q (place o) (Jump.tile t z) y =
      Jump.mean (graph P) q (place (place o z)) (box (3*t)) y := by
  rw [Jump.mean,Jump.mean,Jump.tile_card,Jump.tile,Finset.sum_map]
  refine congrArg (· / ((box (3*t)).card:ℝ)) (Finset.sum_congr rfl fun x _ => ?_)
  exact congrArg (fun i => response (graph P) q y i) (place_add o z x)

theorem Uniform.field (u : Uniform P K l t)
    (ht : 1 ≤ t) (hp : 2*(4*s) < P.val) (hl : l < L) (hL : 6 ≤ L) (hs : L*t ≤ s)
    (hz : z ∈ box (2*s))
    (hS : Disjoint S (ball (4*s) o)) (hq : Fresh (ball (4*s) o) (q ∘ some))
    (ha : At (ghost (graph P) S hh) (erase*q) none
      (Weak.target (position o) z (L*t)) (some y) r) :
    Source.Field (graph P) (r ∘ some) y S (fun i => position o i-z ∈ box t)
      (fun i => position o i-z ∈ box (3*t)) (level betaChi t)
      (K * Jump.mean (graph P) (r ∘ some) (place o) (Jump.tile t z) y) := by
  have h₀ := (Nat.mul_le_mul_right t hL).trans hs
  have h₁ := Nat.mul_le_mul_right t hl.le
  have h₂ := recenter hp hs hz hq ha
  have h₃ : Fresh (ball (l*t) (place o z)) (r ∘ some) :=
    ⟨h₂.1,h₂.2.1,fun i hi => h₂.2.2 _ (ball_mono _ h₁ hi)⟩
  have h₄ : y ∉ ball (l*t) (place o z) := by
    rw [shifted_ball (by omega : 2*(2*s+l*t) < P.val) hz]
    exact Remote.entrance ht hl hs hz (position_step (by omega : 2*(3*s+1) < P.val) o) ha
  have h₅ : Disjoint S (ball (l*t) (place o z)) := by
    refine hS.mono_right ?_
    intro i hi
    have hi' := (shifted_ball (by omega : 2*(2*s+l*t) < P.val) hz).mp hi
    rw [mem_iff,mem_box_norm]
    exact (norm_le_norm_sub_add (position o i) z).trans
      ((add_le_add (mem_box_norm.mp hi') (mem_box_norm.mp hz)).trans
        (by exact_mod_cast (show l*t+2*s ≤ 4*s by omega)))
  have he (n : ℕ) (hn : n ≤ s) :
      (fun i => position o i-z ∈ box n) = (fun i => i ∈ ball n (place o z)) := by
    funext i
    exact propext (shifted_ball (by omega : 2*(2*s+n) < P.val) hz).symm
  rw [he _ (by omega : t ≤ s),he _ (by omega : 3*t ≤ s),tile_mean]
  exact u _ _ h₅ _ h₃ _ h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

/-! A torus entrance leaves every radius of the smaller neighborhood
intact. Embed its free cube to lower bound the ordinary response on
the translated sampling window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open Scaling.Thermal Scaling.Thermal.Length
open Critical (mem_box_norm)
open Critical.Drop (axial)
open Bridge (response)
open Weak (ghost level erase)
open Weak.Lower (portion)
open Weak.Choose (At)
open Jump (tile tile_card tile_size mem_tile tile_subset)

variable {P : Side} {s t L B : ℕ} {o y : Cube P} {z : Site} {c h f : ℝ}
    {S : Finset (Cube P)} {q r : Option (Cube P) → ℝ} {hh : 0 ≤ h}

theorem sample_lower (hp : 2*(L*t) < P.val) (hL : 6 ≤ L)
    (hi : Remote.Inner betaChi c t)
    (he : 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤ c/2 * level betaChi t^2)
    {u : Cube P → ℝ} (hu : Fresh (ball (L*t) (place o z)) u)
    (i : Site) (hx : i ∈ tile t z) (j : Site) (hy : j ∈ tile t z) :
    c/2 * level betaChi t^2 ≤ response (graph P) u (place o i) (place o j) := by
  let β : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  let T := Arrival.place (L*t) 0
  have h₀ : Linear.Clear (N := L*t) 1 (0+0) (L*t) :=
    ⟨zero_le_one,le_rfl,fun x hx => by simpa using hx,fun _ _ => rfl⟩
  have h₁ (x : Site) (hm : x ∈ tile t z) :
      place (place o z) (T (x-z)).val = place o x := by
    have hroom : ∀ a ∈ box (L*t), (0:Site)+a ∈ box (L*t) := fun _ h => by simpa using h
    have hv : x-z ∈ box (L*t) :=
      Critical.Cut.box_subset (Nat.mul_le_mul_right _ (by omega)) (mem_tile.mp hm)
    unfold T
    rw [Arrival.place_eq hroom _ hv,zero_add,← place_add,sub_add_cancel]
  have h₂ := embed hp hu (T (i-z)) (T (j-z))
  rw [h₁ i hx,h₁ j hy] at h₂
  exact (Remote.Inner.pair (β := β) (π := id) (q := 1) (w := 0) (z := 0)
    (x := i-z) (y := j-z) hi hL he h₀ (by simpa using mem_tile.mp hx)
      (by simpa using mem_tile.mp hy)).trans h₂

theorem traits (hp : 2*(4*s) < P.val) (hL : 6 ≤ L) (hs : L*t ≤ s) (ht : 1 ≤ t)
    (hB : 6 ≤ B) (hC : 54 * Critical.slidingConstant * Weak.Lower.expense ≤ B)
    (hb : B ≤ s) (hi : Remote.Inner betaChi c t) (hc : 0 < c)
    (he : 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤ c/2 * level betaChi t^2)
    (hz : z ∈ box (2*s)) (hq : Fresh (ball (4*s) o) (q ∘ some))
    (hv : 0 < q none) (hf : 0 ≤ f) (hf' : f ≤ level betaChi s * Real.sqrt (q none))
    (hcap : ∀ i ∈ box (3*s), response (ghost (graph P) S hh) q (some (place o i)) none ≤ f)
    (hu : Jump.full (graph P) (q ∘ some) (place o) betaChi s)
    (ha : At (ghost (graph P) S hh) (erase*q) none
      (Weak.target (position o) z (L*t)) (some y) r)
    (hd : Jump.observed (graph P) S hh (place o) q s (Function.update r none (q none)) ≤
      Jump.threshold betaChi (portion B) s t) :
    Jump.Traits (graph P) (place o) (r ∘ some) betaChi (portion B) (Remote.factor c)
      (tile t z) s t y := by
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hq' : 0 ≤ q := by rintro (_|i); exact hv.le; exact hq.1 i
  have h₀ := (Nat.mul_le_mul_right t hL).trans hs
  have hr := ha.entered.nonnegative
  have hr' := ha.entered.decrease
  have hz' : r none = 0 := by rw [ha.clean]; simp [erase]
  have h₁ := Jump.clock_of_interior (graph P) S hh (place o) hβ ht h₀ hB hC hb
    (interior hB hp hq) hq' hv hf hf' hcap hr hr' hd (Finset.Subset.refl (box (2*s)))
  have h₂ := Jump.full_erased (graph P) S hh (place o) hr hr' hu
  have h₃ := recenter hp hs hz hq ha
  have h₄ : Remote.Ready (graph P) (r ∘ some) (place o) betaChi B s t (tile t z) := by
    refine ⟨by rw [tile_card]; exact (tile_size ht).1,tile_subset h₀ hz,?_,?_⟩
    · simpa only [Weak.Lower.bad,Function.comp_apply,Jump.erase_response _ _ _ hz'] using
        h₁.bad_le z hz
    simpa only [Jump.full,Function.comp_apply,Jump.erase_response _ _ _ hz'] using h₂
  refine ⟨h₄.bound,fun i h => h₄.upper i (h₄.inside h),
    h₄.mean_lower hβ ht hc (fun _ h => mem_tile.mp h) ?_ ?_
      (sample_lower (by omega) hL hi he h₃) y⟩
  · intro i hx j hy h
    have h₅ {x} (hx : x ∈ box (3*s)) := position_place (by omega : 2*(3*s) < P.val) o hx
    exact (h₅ (h₄.inside hx)).symm.trans
      ((congrArg (position o) h).trans (h₅ (h₄.inside hy)))
  intro i hx
  apply h₃.2.2
  rw [shifted_ball (by omega : 2*(2*s+L*t) < P.val) hz,
    position_place (by omega : 2*(3*s) < P.val) o (h₄.inside hx)]
  exact Critical.Cut.box_subset (Nat.mul_le_mul_right t (by omega)) (mem_tile.mp hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

/-! An initial price for every finite radius. At an actual hit,
the diagonal of the terminal site has radius one. This argument
works uniformly over all periodic cubes and all outside fields. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Bridge (response response_nonneg)
open Weak (ghost level erase erase_nonneg erase_le response_erase)

variable {P : Side} {l t : ℕ} {K K' : ℝ}

theorem Uniform.mono (h : Uniform P K l t) (hK : K ≤ K') : Uniform P K' l t := by
  intro o S hS q hq y hy a ha u hu hv f hf hf' hcap
  exact (h o S hS q hq y hy a ha u hu hv f hf hf' hcap).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK
      (div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) (Nat.cast_nonneg _))) hf.le)

theorem finite (P : Side) (hl : 1 ≤ l) (t : ℕ) :
    Uniform P (((box (3*t)).card:ℝ) * level betaChi t ^ 2) l t := by
  intro o S _ q hq a _ h hh v hv _ f hf _ hcap
  let T := box (3*t)
  let A := Source.physical (fun i => i ∈ ball t o)
  let U := Source.table q v
  have hu (j) (hj : A j) : j ≠ none ∧ U j = 1 ∧ ∃ x ∈ T, (some ∘ place o) x = j := by
    cases j with
    | none => exact False.elim hj
    | some i =>
      have hi : i ∈ ball t o := hj
      exact ⟨by simp,hq.2.2 i (ball_mono _ (Nat.le_mul_of_pos_left t hl) hi),
        position o i,Critical.Cut.box_subset (show t ≤ 3*t by omega) (mem_iff.mp hi),
        congrArg some (place_position o i)⟩
  have hx : ∀ j : Option (Cube P), j ≠ none → erase j = (1:ℝ) := by
    rintro (_|i) hi
    · exact (hi rfl).elim
    rfl
  have h₀ := Remote.first (ghost (graph P) S hh) (Source.table_nonneg hq.1 hv.le)
    erase_nonneg erase_le hx (some a) T (some ∘ place o) hf.le hu (by
      rintro (_|i) hi
      · exact False.elim hi
      exact hcap i (ball_mono _ (by omega : t ≤ 3*t) hi))
  simp only [Function.comp_apply,response_erase] at h₀
  refine (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans_eq ?_
  have hT : 0 < ((box (3*t)).card:ℝ) := by rw [PhaseDiagram.Pressure.box_card]; positivity
  change f * (∑ x ∈ box (3*t), response (graph P) q a (place o x)) * _ =
    _ * Jump.mean (graph P) q (place o) (box (3*t)) a * f
  unfold Jump.mean
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
