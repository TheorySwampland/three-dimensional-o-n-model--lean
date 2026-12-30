module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The far ends of a corner combination can be put on the other side.
The change is a translation difference of the cut through one plane, up
to moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The box with the ends p and q in the direction j. -/
@[expose] def tube (a b : Site) (j : Fin 3) (p q : ℤ) (σ : Ω) : ℝ :=
  logZ (cuboid (update a j p) (update b j q)) σ

/-- The cut of the box from p to q by the plane x. -/
@[expose] def slit (a b : Site) (j : Fin 3) (p q x : ℤ) (σ : Ω) : ℝ :=
  tube a b j p q σ - tube a b j p x σ - tube a b j x q σ

theorem tube_shift (a b : Site) (j : Fin 3) (p q : ℤ) (s : ℕ) (σ : Ω) :
    tube a b j p q (StatisticalMechanics.shift (jump s j) σ) = tube a b j (p+s) (q+s) σ := by
  rw [tube,tube,logZ_shift,move_cuboid,jump_add,jump_add]
  simp only [update_self,update_idem]

theorem tame_slit {C : ℕ → ℝ} {K s S : ℕ} (hs : 2 ≤ s) (hS : S ≤ K*s)
    (hx : ∀ (a b : Site) (j : Fin 3) (c d : ℤ) (g S : ℕ), 2 ≤ g → c + g ≤ d → d ≤ b j → S ≤ K*g →
      (∀ i, b i - a i ≤ S) → Tame ν.toMeasure C (across a b j c d)) {a b : Site} (j : Fin 3) (x : ℤ)
    (hab : ∀ i, b i - a i ≤ S) (hj : 4*s ≤ S) :
    Tame ν.toMeasure (fun k => C k + C k) fun σ => slit a b j (x-2*s) (x+s) x σ -
      slit a b j (x-s) (x+2*s) x σ := by
  let a' := update a j (x-2*s)
  let b' := update b j (x+2*s)
  have hs' (i : Fin 3) : b' i - a' i ≤ S := by
    by_cases hi : i = j
    · subst i
      simp only [a',b',update_self]
      omega
    · simp only [a',b',update_of_ne hi]
      exact hab i
  have h₁ := hx a' b' j x (x+s) s S hs le_rfl (by simp only [b',update_self]; omega) hS hs'
  have h₂ := hx a' b' j (x-s) x s S hs (by omega) (by simp only [b',update_self]; omega) hS hs'
  convert h₂.sub h₁ using 2 with σ
  rw [across_eq (by simp only [a',update_self]; omega) (by simp only [b',update_self]; omega),
    across_eq (by simp only [a',update_self]; omega) (by simp only [b',update_self]; omega)]
  simp only [slit,tube,a',b',update_idem]
  ring

private theorem turn_one {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k)
    (hx : ∀ (a b : Site) (j : Fin 3) (c d : ℤ) (g S : ℕ), 2 ≤ g → c + g ≤ d → d ≤ b j → S ≤ 4*g →
      (∀ i, b i - a i ≤ S) → Tame ν.toMeasure C (across a b j c d)) {s R : ℕ} (hs : 2 ≤ s)
    (e : Fin 3 → Bool) (l : Site) {j : Fin 3} (hj : e j = true)
    (hR : ∀ i, -(R:ℤ) ≤ l i - s ∧ l i + 2*s ≤ R) :
    Slack ν s R (fun k => 8*(C k + C k)) fun σ => corner s e l σ - corner s (update e j false) l σ := by
  let r : Site := fun i => l i + s
  let a (h : Fin 3 → Bool) : Site := fun i => if e i then ends e h l r i else reach s e l i
  let b (h : Fin 3 → Bool) : Site := fun i => if e i then reach s e l i else ends e h l r i
  let I := univ.filter fun h : Fin 3 → Bool => h j = false
  have hend (h : Fin 3 → Bool) (i : Fin 3) : l i ≤ ends e h l r i ∧ ends e h l r i ≤ l i + s := by
    simp only [ends,r]
    split_ifs <;> omega
  have hreach (i : Fin 3) : reach s e l i = if e i then l i + 2*s else l i - s := rfl
  have hab (h : Fin 3 → Bool) (i : Fin 3) : -(R:ℤ) ≤ a h i ∧ b h i ≤ R ∧
      b h i - a h i ≤ ((4*s : ℕ):ℤ) := by
    have h₁ := hend h i
    have h₂ := hR i
    have h₃ := hreach i
    simp only [a,b]
    push_cast
    split_ifs at h₃ ⊢ <;> omega
  have h₁ (σ : Ω) : corner s e l σ = ∑ h ∈ I, sign h * (tube (a h) (b h) j (l j) (l j+2*s) σ -
      tube (a h) (b h) j (l j+s) (l j+2*s) σ) := by
    rw [corner_wedge,wedge_axis e l _ _ j]
    refine sum_congr rfl fun h _ => congrArg (sign h * ·) ?_
    rw [ite_eq_left hj,one_mul]
    have hh (x : ℤ) : span e (update (ends e h l r) j x) (reach s e l) =
        cuboid (update (a h) j x) (update (b h) j (l j+2*s)) := by
      refine congrArg₂ cuboid (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : i = j
      · subst i
        simp [hj]
      · simp [a,update_of_ne hi]
      · subst i
        simp [hj,reach]
      · simp [b,update_of_ne hi]
    exact congrArg₂ (· - ·) (congrArg (logZ · σ) (hh _)) (congrArg (logZ · σ) (hh _))
  have h₂ (σ : Ω) : corner s (update e j false) l σ = ∑ h ∈ I, sign h *
      (tube (a h) (b h) j (l j-s) (l j+s) σ - tube (a h) (b h) j (l j-s) (l j) σ) := by
    rw [corner_wedge,wedge_axis _ l _ _ j]
    refine sum_congr rfl fun h _ => congrArg (sign h * ·) ?_
    rw [update_self,ite_eq_right (by simp),neg_one_mul,neg_sub]
    have hh (x : ℤ) : span (update e j false) (update (ends (update e j false) h l r) j x)
        (reach s (update e j false) l) = cuboid (update (a h) j (l j-s)) (update (b h) j x) := by
      refine congrArg₂ cuboid (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : i = j
      · subst i
        simp [reach]
      · simp [a,ends,reach,update_of_ne hi]
      · subst i
        simp
      · simp [b,ends,reach,update_of_ne hi]
    exact congrArg₂ (· - ·) (congrArg (logZ · σ) (hh _)) (congrArg (logZ · σ) (hh _))
  let Y (σ : Ω) := ∑ h ∈ I, sign h * slit (a h) (b h) j (l j-s) (l j+2*s) (l j) σ
  have hY : Supported R Y := by
    refine Supported.sum _ fun h _ => Supported.mul (((Supported.logZ fun i => ?_).sub
      (Supported.logZ fun i => ?_)).sub (Supported.logZ fun i => ?_)) _
    all_goals
      have h₃ := hab h i
      have h₄ := hR i
      by_cases hi : i = j
      · subst i
        simp only [update_self]
        omega
      · simp only [update_of_ne hi]
        omega
  have hrest := Tame.sum I (w := fun h => sign h) (W := 8) (F := fun h σ =>
      slit (a h) (b h) j (l j+s-2*s) (l j+s+s) (l j+s) σ -
        slit (a h) (b h) j (l j+s-s) (l j+s+2*s) (l j+s) σ)
    (fun k => add_nonneg (hC k) (hC k)) (by
      simp only [abs_sign,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_filter_le _ _).trans (by simp))
    fun h _ => tame_slit hs (S := 4*s) le_rfl hx j (l j+s) (fun i => (hab h i).2.2) le_rfl
  have hf := (Slack.flux_one (ν := ν) (s := s) (C := fun _ => 0) hY (fun _ => le_rfl) j).add
    (Slack.of_tame hrest)
  convert hf using 2 with k σ
  · ring
  · rw [h₁,h₂]
    simp only [Y,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    simp only [slit,tube_shift]
    rw [show l j+s-2*s = l j-s by ring,show l j+s+s = l j+2*s by ring,show l j+s-s = l j by ring,
      show l j-s+s = l j by ring,show l j+2*s+s = l j+s+2*s by ring]
    ring

/-- All orientations give the same corner combination. -/
theorem slack_turn (hν : IsFreeBoundaryState betaChi ν) (Q : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (s : ℕ) (l : Site), 2 ≤ s → (∀ i, |l i| ≤ Q*s) →
      Slack ν s ((3*Q+3)*s) C fun σ => corner s (fun _ => true) l σ - corner s e l σ := by
  obtain ⟨C,hC,hx⟩ := tame_across hν 4
  have hD (k : ℕ) : 0 ≤ 8*(C k + C k) := by have := hC k; positivity
  refine ⟨fun k => 3*(8*(C k + C k)),fun k => by have := hC k; positivity,?_⟩
  intro e s l hs hl
  have hR (i : Fin 3) : -(((3*Q+3)*s : ℕ):ℤ) ≤ l i - s ∧ l i + 2*s ≤ ((3*Q+3)*s : ℕ) := by
    have h₃ := abs_le.mp (hl i)
    push_cast
    have h₄ : (0:ℤ) ≤ Q*s := by positivity
    constructor <;> linarith only [h₃.1,h₃.2,h₄,(Int.natCast_nonneg s)]
  have hone (g : Fin 3 → Bool) (j : Fin 3) (c : Bool) (hg : g j = true) :
      Slack ν s ((3*Q+3)*s) (fun k => 8*(C k + C k)) fun σ =>
        corner s g l σ - corner s (update g j c) l σ := by
    cases c
    · exact turn_one hC hx hs g l hg hR
    · rw [← hg,update_eq_self]
      simpa only [sub_self] using Slack.of_tame (Tame.zero hD)
  let e₀ : Fin 3 → Bool := fun _ => true
  let e₁ := update e₀ 0 (e 0)
  let e₂ := update e₁ 1 (e 1)
  have hq : update e₂ 2 (e 2) = e := by
    funext j
    fin_cases j <;> simp [e₂,e₁]
  have c₁ := hone e₀ 0 (e 0) rfl
  have c₂ := hone e₁ 1 (e 1) (by simp [e₁,e₀])
  have c₃ := hone e₂ 2 (e 2) (by simp [e₂,e₁,e₀])
  rw [hq] at c₃
  convert (c₁.add c₂).add c₃ using 2 with k σ
  · ring
  · ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
