module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Shell
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Every wave sees the same rounded shell. The tiles charged to
a crossing have enough margin for one affine chart to agree at
every observation of every prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

open NonGaussian Budget Height Wave Critical Filter
open scoped Topology

structure Layout (δ : ℝ) (M k N s t : ℕ) (J : List Segment) : Prop where
  run : Run k N J
  positive : 0 < k
  nonnegative : 0 ≤ δ
  small : δ + 1/(M:ℝ)^2 ≤ 1/10000
  top : 1000 * (2:ℝ)^N ≤ s
  scale : 3 * (2:ℝ)^N ≤ δ*s
  bottom : 4*t ≤ 2^N
  fit : ∀ e ∈ J, 4*t ≤ 2^e.u

def finalHeight (δ : ℝ) (M k s : ℕ) (J : List Segment) (ω : ℕ → Coeff) (x : Site) :=
  level (base s) ω δ M k J (point x)

def factor (δ : ℝ) (M : ℕ) (J : List Segment) := 12 * U δ M J

theorem factor_pos (δ : ℝ) (M : ℕ) (J : List Segment) : 0 < factor δ M J :=
  mul_pos (by norm_num) (U_pos _ _ _)

variable {M k N s t : ℕ} {J P : List Segment} {δ : ℝ}
    {b : Face} {i : Site} {x : Space}

theorem chart_smooth {r : ℝ} (hr : 0 < r) (b : Face) :
    Continuous (fderiv ℝ (chart r b)) := by
  have h : LipschitzWith (Real.toNNReal (120/r)) (fderiv ℝ (chart r b)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,(derivative _ _ x).fderiv,(derivative _ _ y).fderiv,
      Real.coe_toNNReal _ (by positivity)]
    exact (linear_lip hr b x y).trans_eq (by ring)
  exact h.continuous

theorem part_box (hi : i ∈ part s N b) : i ∈ box (2*s) := by
  rw [mem_box_norm,Nat.cast_mul,Nat.cast_two]
  exact (part_in hi).2.trans (by linarith only [Nat.cast_nonneg (α := ℝ) s])

theorem active_box (hi : i ∈ active s N) : i ∈ box (2*s) := by
  obtain ⟨_,hb⟩ := hi
  exact part_box hb

namespace Layout

/-- Choose fixed margins after the length, the outer stopping
radius and the amplitude have been fixed. -/
theorem margin {δ : ℝ} (hδ : 0 < δ) (B : ℕ) :
    ∃ g : ℕ, 2 ≤ g ∧ 1000 ≤ 2^(g-2) ∧ B ≤ 2^(g-2) ∧
      3 ≤ δ * (2:ℝ)^(g-2) := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max (max (1000:ℝ) B) (3/δ)) one_lt_two
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hr
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hu
  refine ⟨r+2,by omega,?_,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    exact_mod_cast ha.le
  · rw [Nat.add_sub_cancel]
    exact_mod_cast hb.le
  rw [Nat.add_sub_cancel,mul_comm]
  exact (div_le_iff₀ hδ).mp hv.le

theorem dyadic {m g : ℕ} (h : Run k N J) (hk : 0 < k) (hδ : 0 ≤ δ)
    (hsm : δ + 1/(M:ℝ)^2 ≤ 1/10000) (hg : 1000 ≤ 2^g)
    (hd : 3 ≤ δ * (2:ℝ)^g) (hs : 2^(N+g) ≤ s)
    (ht : m+2 ≤ N) (hu : ∀ e ∈ J, m+2 ≤ e.u) :
    Layout δ M k N s (2^m) J := by
  have hs' : (2:ℝ)^g * 2^N ≤ s := by
    rw [← pow_add,add_comm]
    exact_mod_cast hs
  refine ⟨h,hk,hδ,hsm,?_,?_,?_,fun e he => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hg : (1000:ℝ) ≤ 2^g)
      (by positivity)).trans hs'
  · refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (2:ℝ)^N)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs' hδ
  · rw [show (4:ℕ) = 2^2 by norm_num,mul_comm,← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ht
  · rw [show (4:ℕ) = 2^2 by norm_num,mul_comm,← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (hu e he)

/-- The numerical selection allows the list to be empty. Reserve
two of its unused outer levels for the terminal translates, so
even an empty list gives the same crossing estimate. -/
theorem of_record {m n g D : ℕ} {X : ℕ → ℝ} {η : ℝ}
    (h : Admissible X η M k D (n-g) J) (hM : 0 < M) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hsm : δ + 1/(M:ℝ)^2 ≤ 1/10000)
    (hg : 2 ≤ g) (hr : 1000 ≤ 2^(g-2)) (hd : 3 ≤ δ * (2:ℝ)^(g-2))
    (hs : 2^n ≤ s) (hm : m+g ≤ n) (hu : ∀ e ∈ J, m+g ≤ e.u) :
    Layout δ M k (n-(g-2)) s (2^m) J := by
  have hr' := Run.of_admissible (h.mono (by omega : n-g ≤ n-(g-2))) hM hk
  refine dyadic hr' hk hδ hsm hr hd ?_ (by omega) ?_
  · rwa [Nat.sub_add_cancel (by omega : g-2 ≤ n)]
  · intro e he
    have := hu e he
    omega

theorem room {n g B : ℕ} (hg : g ≤ n) (hs : 2^n ≤ s)
    (hb : B ≤ 2^(g-2)) : B * 2^(n-(g-2)) ≤ s := by
  refine (Nat.mul_le_mul_right _ hb).trans ?_
  rwa [← pow_add,Nat.add_sub_of_le (by omega : g-2 ≤ n)]

theorem pos (h : Layout δ M k N s t J) : 0 < (s:ℝ) :=
  lt_of_lt_of_le (by positivity) h.top

theorem variation (h : Layout δ M k N s t J) (b : Face) :
    Variation (chart s b) N (48*δ) := chart_variation h.pos h.nonnegative h.scale b

/-- With at least one available scale per segment, every wave's
Lipschitz cost fits within the ratio of the two side lengths. -/
private theorem fit_length (hL : Run k N J) (hk : 0 < k) (hδ : 0 ≤ δ)
    (hsm : δ + 1/(M:ℝ)^2 ≤ 1/10000)
    (hb : 4*t ≤ 2^N) (hl : ∀ e ∈ J, 4*t ≤ 2^e.u) :
    4*(t:ℝ) * U δ M J ≤ (2:ℝ)^N := by
  induction J generalizing N with
  | nil =>
    have ht : 4*(t:ℝ) ≤ 2^N := by exact_mod_cast hb
    simpa [U,longCount,shortCount] using ht
  | cons e J ih =>
    have ht := ih hL.tail (hl e List.mem_cons_self) (fun j hj => hl j (.tail _ hj))
    obtain ⟨ha,hb'⟩ := error_bounds hδ hk (le_refl (layers k e)) 0 M
    have ha' := ha.trans (hb'.trans hsm)
    have hpos := amplitude_nonneg hδ M k e
    have he : Real.exp (12*amplitude δ M k e * layers k e) ≤ 2 := by
      refine (Real.exp_bound_div_one_sub_of_interval (by positivity)
        (by linarith only [ha'])).trans ?_
      rw [div_le_iff₀ (by linarith only [ha'])]
      linarith only [ha']
    have ho := dyadic_le ((hL.lt hk List.mem_cons_self).trans_le
      (hL.bounded e List.mem_cons_self) : e.u+1 ≤ N)
    rw [pow_succ] at ho
    rw [U_cons _ _ hk,mul_comm (Real.exp _),← mul_assoc]
    exact (mul_le_mul ht he (Real.exp_pos _).le (by positivity)).trans ho

theorem width (h : Layout δ M k N s t J) :
    80 * (t:ℝ) * factor δ M J ≤ (s:ℝ) := by
  have hu := fit_length h.run h.positive h.nonnegative h.small h.bottom h.fit
  unfold factor
  linarith only [hu,h.top,show 0 < (2:ℝ)^N by positivity]

theorem move (h : Layout δ M k N s t J) (hp : P.Sublist J) (ω : ℕ → Coeff) (x : Space) :
    ‖compose ω δ M k P x - x‖ ≤ (2:ℝ)^N := by
  refine ((h.run.sublist hp).move ω h.nonnegative M h.positive x).trans ?_
  exact mul_le_of_le_one_left (by positivity) (by linarith only [h.small])

theorem equal (h : Layout δ M k N s t J) (hi : i ∈ part s N b)
    (hp : P.Sublist J) (ω : ℕ → Coeff) (hx : ‖x-point i‖ ≤ 32*(2:ℝ)^N) :
    level (base s) ω δ M k P x = level (chart s b) ω δ M k P x := by
  refine (part_chart h.pos h.top hi ?_).symm
  have hd := h.move hp ω x
  linarith only [hd,hx,norm_sub_le_norm_sub_add_norm_sub (compose ω δ M k P x) x (point i),
    norm_nonneg (x-point i)]

theorem derivative_eq (h : Layout δ M k N s t J) (hi : i ∈ part s N b)
    (hp : P.Sublist J) (ω : ℕ → Coeff) (hx : ‖x-point i‖ ≤ 16*(2:ℝ)^N) :
    fderiv ℝ (level (base s) ω δ M k P) x = fderiv ℝ (level (chart s b) ω δ M k P) x := by
  refine Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) ?_
  have he : ∀ᶠ y in 𝓝 x, dist y x < (2:ℝ)^N :=
    Metric.ball_mem_nhds x (by positivity)
  filter_upwards [he] with y hy
  rw [dist_eq_norm] at hy
  exact h.equal hi hp ω (by
    linarith only [hx,hy,norm_sub_le_norm_sub_add_norm_sub y x (point i),norm_nonneg (y-x)])

theorem head_sublist (h : Layout δ M k N s t J) {e : Segment} (he : e ∈ J) :
    (Experiment.past J e ++ [e]).Sublist J := by
  obtain ⟨L,T,rfl⟩ := List.mem_iff_append.mp he
  rw [h.run.past_eq h.positive]
  exact (List.Sublist.refl L).append (List.singleton_sublist.mpr List.mem_cons_self)

theorem value_eq (h : Layout δ M k N s t J) (hi : i ∈ part s N b)
    {e : Segment} (he : e ∈ J) (ω : ℕ → Coeff) (hx : ‖x-point i‖ ≤ 32*(2:ℝ)^N) :
    value (base s) δ M k J e ω x = value (chart s b) δ M k J e ω x :=
  h.equal hi (h.head_sublist he) ω hx

theorem center_le (h : Layout δ M k N s t J) {e : Segment}
    (he : e ∈ J) (i : Site) :
    ‖center e.u i-point i‖ ≤ (2:ℝ)^N ∧ ‖center e.v i-point i‖ ≤ (2:ℝ)^N := by
  rw [norm_sub_rev,norm_sub_rev (center e.v i)]
  have hv := dyadic_le (h.run.bounded e he)
  exact ⟨(center_near _ _).trans ((dyadic_le (h.run.lt h.positive he).le).trans hv),
    (center_near _ _).trans hv⟩

theorem slope_eq (h : Layout δ M k N s t J) (hi : i ∈ part s N b)
    {e : Segment} (he : e ∈ J) (ω : ℕ → Coeff) :
    slope (base s) δ M k J e ω (center e.v i) =
      slope (chart s b) δ M k J e ω (center e.v i) := by
  have hp := (List.sublist_append_left _ [e]).trans (h.head_sublist he)
  exact congrArg norm (h.derivative_eq hi hp ω (by
    linarith only [(h.center_le he i).2,norm_nonneg (center e.v i-point i)]))

theorem in_parent (h : Layout δ M k N s t J) {e : Segment} (he : e ∈ J)
    (hx : ‖x-center e.v i‖ ≤ 16*(2:ℝ)^e.v) : ‖x-point i‖ ≤ 32*(2:ℝ)^N := by
  linarith only [hx,(h.center_le he i).2,dyadic_le (h.run.bounded e he),
    norm_sub_le_norm_sub_add_norm_sub x (center e.v i) (point i),norm_nonneg (x-center e.v i)]

theorem child_eq (h : Layout δ M k N s t J) (hi : i ∈ part s N b)
    {e : Segment} (he : e ∈ J) (ω : ℕ → Coeff) :
    value (base s) δ M k J e ω (center e.u i) =
      value (chart s b) δ M k J e ω (center e.u i) :=
  h.value_eq hi he ω (by
    linarith only [(h.center_le he i).1,norm_nonneg (center e.u i-point i)])

variable {I : Type} {loc : I → Site} {K A a : ℝ} {z : I}

theorem event_eq (h : Layout δ M k N s t J) (hi : loc z ∈ part s N b)
    {e : Segment} (he : e ∈ J) (w : List I) (ω : ℕ → Coeff) :
    ω ∈ events (base s) loc K A δ M k J e z w ↔
      ω ∈ events (chart s b) loc K A δ M k J e z w := by
  simp only [events,test,Set.mem_ofPred_eq,screen,h.slope_eq hi he ω,h.child_eq hi he ω]
  have eq (j : I) (hj : enlarged 8 e.v (loc z) (loc j)) :
      value (base s) δ M k J e ω (point (loc j)) =
        value (chart s b) δ M k J e ω (point (loc j)) := by
    have hx := Inside.norm_sub hj
    rw [← mul_assoc,show (2:ℝ)*8 = 16 by norm_num] at hx
    exact h.value_eq hi he ω (h.in_parent he hx)
  constructor
  · intro ht
    refine First.weaken ht (fun _ hz => hz) (fun j hj hy => ?_)
    rw [← eq j hy]
    exact hj hy
  · intro ht
    refine First.weaken ht (fun _ hz => hz) (fun j hj hy => ?_)
    rw [eq j hy]
    exact hj hy

theorem weight_eq (h : Layout δ M k N s t J) (hi : loc z ∈ part s N b)
    (w : List I) (ω : ℕ → Coeff) :
    NonGaussian.Height.weight a J (events (base s) loc K A δ M k J) z w ω =
      NonGaussian.Height.weight a J (events (chart s b) loc K A δ M k J) z w ω := by
  unfold NonGaussian.Height.weight
  congr 1
  exact List.map_congr_left fun _ he => by rw [h.event_eq hi he w ω]

theorem prices {P : Site → I} (h : Layout δ M k N s t J)
    (hp : ∀ i ∈ box (3*s), loc (P i) = i) (i : Site) (hi : i ∈ box (3*s))
    (hz : i ∈ active s N) :
    ∃ b, i ∈ part s N b ∧ ∀ w ω,
      NonGaussian.Height.weight a J (events (base s) loc K A δ M k J) (P i) w ω =
      NonGaussian.Height.weight a J (events (chart s b) loc K A δ M k J) (P i) w ω := by
  obtain ⟨b,hb⟩ := hz
  exact ⟨b,hb,fun w ω => h.weight_eq (by rwa [hp i hi]) w ω⟩

end Layout

theorem measurable_value (s : ℝ) (δ : ℝ) (M k : ℕ) (J : List Segment)
    (e : Segment) (x : Space) :
    Measurable fun ω => value (base s) δ M k J e ω x := by
  have : OpensMeasurableSpace Coeff := inferInstance
  have : SecondCountableTopology Coeff := inferInstance
  have : OpensMeasurableSpace (ℕ → Coeff) := Pi.opensMeasurableSpace
  exact ((continuous_level (base_continuous s) δ M k (Experiment.past J e ++ [e])).comp
    (continuous_id.prodMk (continuous_const (y := x)))).measurable

theorem measurable_slope (s : ℝ) (δ : ℝ) (M k : ℕ) (J : List Segment)
    (e : Segment) (x : Space) :
    Measurable fun ω => slope (base s) δ M k J e ω x := by
  have : OpensMeasurableSpace Coeff := inferInstance
  have : SecondCountableTopology Coeff := inferInstance
  have : OpensMeasurableSpace (ℕ → Coeff) := Pi.opensMeasurableSpace
  have h := measurable_fderiv_with_param ℝ
    (f := fun ω => level (base s) ω δ M k (Experiment.past J e))
    (continuous_level (base_continuous s) δ M k (Experiment.past J e))
  exact (h.comp (measurable_id.prodMk
    (show Measurable (fun _ : ℕ → Coeff => x) from measurable_const))).norm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
