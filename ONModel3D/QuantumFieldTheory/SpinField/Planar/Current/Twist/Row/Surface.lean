module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Budget

/-! A crossing of the central box supplies the full collection of
first hits on the actual field graph. Each chart pays only for
ordinary endpoints in its own complete top tiles. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

/-- Use the first integer number of levels covering one sixty-fourth
of the outer length. One step of overshoot still fits in the shell. -/
theorem levels {s t : ℕ} {V : ℝ} (ht : 1 ≤ t) (hv : 0 < V)
    (hh : 80 * (t:ℝ) * V ≤ (s:ℝ)) :
    ∃ n : ℕ, (s:ℝ) ≤ 64 * V * n * t ∧ 4 * (n:ℝ) * t * V + V ≤ (s:ℝ)/8 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht'
  let n := Nat.ceil ((s:ℝ)/(64*V*t))
  refine ⟨n,?_,?_⟩
  · have h₀ : (s:ℝ) ≤ n * (64*V*t) :=
      (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    exact h₀.trans_eq (by ring)
  have h₁ : ((n:ℝ)-1)*(64*V*t) < (s:ℝ) :=
    (lt_div_iff₀ (by positivity)).mp
      (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
  linarith only [h₁,hh,le_mul_of_one_le_left hv.le ht']


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Layout

open NonGaussian Budget Height Wave Critical
open Scaling.Thermal.Length.Remote
open scoped ENNReal

variable {δ A K a : ℝ} {M k N s t n : ℕ} {J : List Segment}

theorem surface (h : Layout δ M k N s t J)
    (hcap : 4*(n:ℝ)*t*factor δ M J + factor δ M J ≤ (s:ℝ)/8) (ω : ℕ → Coeff) :
    Screen.Surface (finalHeight δ M k s J ω) (factor δ M J) s t n := by
  have hu := factor_pos δ M J
  refine ⟨hu,fun x y => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · rw [add_comm,← sub_le_iff_le_add]
    change base s (compose ω δ M k J (point x)) - base s (compose ω δ M k J (point y)) ≤ _
    have hl := norm_compose_lipschitz ω h.nonnegative M h.positive J (point x) (point y)
    refine (le_abs_self _).trans ((base_lip _ _ _).trans
      ((mul_le_mul_of_nonneg_left (hl.trans
        (mul_le_mul_of_nonneg_left (point_step x y) (U_pos _ _ _).le)) (by norm_num)).trans_eq ?_))
    unfold factor
    ring
  · let y := compose ω δ M k J (point x)
    change 0 ≤ base s y at hx
    have hm : ‖y-point x‖ ≤ (2:ℝ)^N := h.move (List.Sublist.refl J) ω _
    have ht := h.bottom
    have ht' : (4:ℝ)*t ≤ 2^N := by exact_mod_cast ht
    have hb : ‖x‖ ≤ 8*(s:ℝ)/5 := by
      refine site_bound (by positivity) fun j => ?_
      have hd : |y j - point x j| ≤ (2:ℝ)^N := (abs_coord_le (y-point x) j).trans hm
      have ha := abs_sub_abs_le_abs_sub (point x j) (y j)
      rw [abs_sub_comm] at ha
      linarith only [base_outer h.pos hx j,h.top,hd,ha,h.pos]
    linarith only [h.top,ht',hb,Nat.cast_nonneg (α := ℝ) t]
  · have he := base_lip s (compose ω δ M k J (point x)) (point x)
    rw [base_inner h.pos (mem_box_norm.mp hx)] at he
    change _ ≤ base s (compose ω δ M k J (point x))
    linarith only [(abs_le.mp he).1,h.move (List.Sublist.refl J) ω (point x),
      h.top,hcap,hu,h.pos]

theorem covers (h : Layout δ M k N s t J)
    (hcap : 4*(n:ℝ)*t*factor δ M J + factor δ M J ≤ (s:ℝ)/8)
    (ω : ℕ → Coeff) (x : Site) (hx : 0 ≤ finalHeight δ M k s J ω x)
    (h₁ : finalHeight δ M k s J ω x < 4*(n:ℝ)*t*factor δ M J + factor δ M J)
    (i : Site) (hi : x-i ∈ box (4*t)) : i ∈ active s N := by
  refine active_of_mem (x := compose ω δ M k J (point x)) h.pos h.top hx (h₁.trans_le hcap) ?_
  have ht : ((4*t:ℕ):ℝ) ≤ 2^N := by exact_mod_cast h.bottom
  have hm := (point_step x i).trans (mul_le_mul_of_nonneg_left
    ((mem_box_norm.mp hi).trans ht) zero_le_two)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (point x) _).trans
    ((add_le_add (h.move (List.Sublist.refl J) ω _) hm).trans_eq (by ring))

theorem accurate (h : Layout δ M k N s t J) (hA : 7 ≤ A) (ω : ℕ → Coeff) :
    Screen.Accurate (finalHeight δ M k s J ω) (active s N) A J
      (fun e => value (base s) δ M k J e ω)
      (fun e => slope (base s) δ M k J e ω) t := by
  constructor
  intro i hi e he
  obtain ⟨b,hb⟩ := hi
  obtain ⟨E,D,hE,hD,hd⟩ :=
    h.run.accurate (i := i) (h.variation b) h.positive h.nonnegative h.small ω he hA
  refine ⟨E,D,fun x hx => ?_,fun y hy => ?_,?_⟩
  · have hm := Inside.norm_sub hx
    rw [← mul_assoc,show (2:ℝ)*8 = 16 by norm_num] at hm
    have hu := h.in_parent he hm
    rw [finalHeight,h.equal hb (List.Sublist.refl J) ω hu,h.value_eq hb he ω hu]
    exact hE _ hm
  · have ht : ((4*t:ℕ):ℝ) ≤ 2^e.u := by exact_mod_cast h.fit e he
    have hm := (point_step y i).trans (mul_le_mul_of_nonneg_left
      ((mem_box_norm.mp hy).trans ht) zero_le_two)
    have hy' : ‖point y - point i‖ ≤ 32*(2:ℝ)^N := by
      have hv := dyadic_le ((h.run.lt h.positive he).le.trans (h.run.bounded e he))
      linarith only [hm,hv,norm_nonneg (point y-point i)]
    rw [h.value_eq hb he ω hy',h.child_eq hb he ω]
    exact hD _ hm
  rw [h.slope_eq hb he ω]
  exact hd

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Bridge.Graph I E} {S : Finset I} {f : ℝ} {hf : 0 ≤ f}
    {p : I → Site} {loc : Option I → Site} {P : Site → I}
    {Q : Option I → ℝ} {x : I} {d L : ℕ}

/-- Distinct terminal translates on each contributing physical word.
Their charges agree with the ordinary endpoint weights up to first
entry of the outer stopping box, also for a root away from the axis. -/
theorem supply (h : Layout δ M k N s t J)
    (hcap : 4*(n:ℝ)*t*factor δ M J + factor δ M J ≤ (s:ℝ)/8)
    (hA : 7 ≤ A) (hK : 2 ≤ K) (ht : 1 ≤ t) (hl : 1 ≤ L) (hs : 6*t ≤ s)
    (hL : (L+3)*t ≤ 2^d) (hd : ∀ e ∈ J, d ≤ e.u)
    (hp : ∀ j, loc (some j) = p j) (hy : ∀ i ∈ box (3*s), p (P i) = i)
    (hx : p x ∉ box (2*s))
    (hj : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (ω : ℕ → Coeff) :
    ∃ u : Screen.Plan p s t L,
      u.ordinary = Screen.prices (active s N) loc P a K A J
        (value (base s) δ M k J) (slope (base s) δ M k J) ω ∧
      u.Supply (Scaling.Thermal.Length.Weak.ghost G S hf) Q x ((n:ℝ≥0∞) * (box t).card) := by
  have ho (e) (he : e ∈ J) := And.intro (hd e he) (h.run.lt h.positive he).le
  have st := Screen.stable (Z := active s N) (a := a) (A := A)
    (F := value (base s) δ M k J) (G := slope (base s) δ M k J)
    (ω := ω) hL hs hK ho hp hy
  have h₁ : 4*t ≤ 2^d :=
    (Nat.mul_le_mul_right t (by omega : 4 ≤ L+3)).trans hL
  have sf := h.surface hcap ω
  have hh := st.records hl sf
    (Screen.preserves h₁ hs hK ho hp hy (h.accurate hA ω) (h.covers hcap ω))
  exact ⟨st.plan,rfl,st.plan.supply_records hh sf ht hx hj⟩

open Scaling.Thermal.Length.Weak (ghost reach target priorMark)

/-- The integrated crossing estimate in the field graph. We sum
over all integer translates, which supplies the volume factor of
the inner window on top of the number of separated heights. -/
theorem integrated (h : Layout δ M k N s t J)
    (hA : 7 ≤ A) (hK : 2 ≤ K) (ht : 1 ≤ t) (hl : 1 ≤ L) (hs : 6*t ≤ s)
    (hL : (L+3)*t ≤ 2^d) (hd : ∀ e ∈ J, d ≤ e.u)
    (hp : ∀ j, loc (some j) = p j) (hy : ∀ i ∈ box (3*s), p (P i) = i)
    (hx : p x ∉ box (2*s))
    (hj : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (ω : ℕ → Coeff) :
    ∃ u : Screen.Plan p s t L,
      u.ordinary = Screen.prices (active s N) loc P a K A J
        (value (base s) δ M k J) (slope (base s) δ M k J) ω ∧
      ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / (64 * factor δ M J)) *
        reach (ghost G S hf) Q (some x) none (target p 0 s) ≤
        ∑ z ∈ box (2*s), Bridge.tested (ghost G S hf) Q (some x) none
          (fun w => u.field z w * priorMark none (target p z t) w) := by
  obtain ⟨n,hn,hcap⟩ := Screen.levels ht (factor_pos δ M J) h.width
  obtain ⟨u,hu,hg⟩ := h.supply (a := a) (S := S) (hf := hf) (Q := Q) hcap hA hK ht hl hs hL hd hp hy hx hj ω
  have hc := Screen.count_le ht (mul_pos (by norm_num : (0:ℝ)<64) (factor_pos δ M J)) hn
  exact ⟨u,hu,(mul_le_mul_of_nonneg_right hc zero_le).trans (u.supply _ _ _ hg)⟩

open MeasureTheory
open Scaling.Thermal.Length.Weak (erase)

variable {μ : Measure (ℕ → Coeff)} [IsProbabilityMeasure μ] {Y : ℝ}

/-- A common table exists for all the field words. Each of the
six bounds uses only ordinary paths and a single global chart.
The loss in the number of levels is paid once for the whole list. -/
theorem payment (h : Layout δ M k N s t J)
    (hA : 7 ≤ A) (hK : 2 ≤ K) (ht : 1 ≤ t) (hl : 1 ≤ L) (hs : 6*t ≤ s)
    (hL : (L+3)*t ≤ 2^d) (hd : ∀ e ∈ J, d ≤ e.u)
    (hp : ∀ j, loc (some j) = p j) (hy : ∀ i ∈ box (3*s), p (P i) = i)
    (hx : p x ∉ box (2*s))
    (hj : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (hY : 0 < Y)
    (hc : ∀ b : Face, NonGaussian.Height.total μ (Screen.ends P s (part s N b))
      (Bridge.ordinary (ghost G S hf) (erase*Q) (some x))
      (NonGaussian.Height.weight a J (events (chart s b) loc K A δ M k J)) ≤
      ENNReal.ofReal Y) :
    ∃ u : Screen.Plan p s t L,
      u.Supply (ghost G S hf) Q x
        (ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / (64 * factor δ M J))) ∧
      u.expense (ghost G S hf) Q x P ≤ ENNReal.ofReal (2*6*Y) := by
  let W (b : Face) := NonGaussian.Height.weight a J (events (chart s b) loc K A δ M k J)
  have hsum := Screen.charts (μ := μ) (Z := active s N) (s := s)
    (a := a) (K := K) (A := A) (J := J) (loc := loc)
    (F := value (base s) δ M k J) (G := slope (base s) δ M k J)
    (ghost G S hf) Q x P (part s N) W
    (h.prices (P := some ∘ P) (fun i hi => (hp _).trans (hy i hi))) hc
  have he : (Fintype.card Face : ℝ≥0∞) * ENNReal.ofReal Y =
      ENNReal.ofReal (2*6*Y/2) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show Fintype.card Face = 6 by simp [Face]]
    push_cast
    ring
  obtain ⟨n,hn,hcap⟩ := Screen.levels ht (factor_pos δ M J) h.width
  exact Screen.payment (finalHeight δ M k s J) ht hl hs
    (mul_pos (by norm_num) (factor_pos δ M J)) hn hK hL
    (fun e he' => ⟨hd e he',(h.run.lt h.positive he').le⟩) hp hy hx hj
    (fun e _ => measurable_value s δ M k J e)
    (fun e _ => measurable_slope s δ M k J e)
    (h.surface hcap) (h.accurate hA) (h.covers hcap) (by positivity) (hsum.trans_eq he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Layout
