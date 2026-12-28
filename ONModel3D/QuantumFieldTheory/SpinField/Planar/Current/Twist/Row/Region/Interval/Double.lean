module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Enlarge.Layer

/-! The normalized field cap does not increase at a dyadic
enlargement. Integer division is used in all octants, including
negative odd coordinates, with multiplicity at most eight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval

open NonGaussian (betaChi)
open NonGaussian.Charge (HasMirrorOrder)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Scaling.Thermal.Length StatisticalMechanics.PhaseDiagram

variable {x y : Site} {F : Site → ℝ} {β : ℝ}

theorem coordinate (hF : HasMirrorOrder F)
    (hxy : ∀ i, |y i| ≤ |x i|) : F x ≤ F y := by
  have step (u : Site) (i : Fin 3) (hi : u i = y i) :
      F (Function.update u i (x i)) ≤ F u := by
    have he := abs_le.mp (hxy i)
    have hu : (0 ≤ x i + u i ∧ 2*u i ≤ x i + u i) ∨
        (x i + u i ≤ 0 ∧ x i + u i ≤ 2*u i) := by
      rcases le_total 0 (x i) with hs|hs
      · rw [abs_of_nonneg hs] at he
        omega
      rw [abs_of_nonpos hs] at he
      omega
    simpa only [axisReflection,add_sub_cancel_right] using hF.axis u i (x i+u i) hu
  let y₁ := Function.update y 0 (x 0)
  let y₂ := Function.update y₁ 1 (x 1)
  have he : Function.update y₂ 2 (x 2) = x := by
    funext i
    fin_cases i <;> simp [y₂,y₁]
  exact he ▸ ((step y₂ 2 (by simp [y₂,y₁])).trans
    ((step y₁ 1 (by simp [y₁])).trans (step y 0 rfl)))

def halve (x : Site) : Site := fun i => x i / 2
def parity (x : Site) : Fin 3 → Fin 2 :=
  fun i => ⟨(x i % 2).toNat,by omega⟩

theorem split_inj : Function.Injective fun x => (parity x,halve x) := by
  intro x y h
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
  funext i
  have hv : x i / 2 = y i / 2 := congrFun h₁ i
  have hp : (x i % 2).toNat = (y i % 2).toNat :=
    congrArg Fin.val (congrFun h₀ i)
  omega

theorem halve_mem {t : ℕ} (hx : x ∈ box (2*t)) : halve x ∈ box t := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  change -((2*t:ℕ):ℤ) ≤ x i ∧ x i ≤ ((2*t:ℕ):ℤ) at hi
  change -(t:ℤ) ≤ x i / 2 ∧ x i / 2 ≤ (t:ℤ)
  omega


theorem sum_double (hF : HasMirrorOrder F) (h₀ : ∀ x, 0 ≤ F x) (t : ℕ) :
    ∑ x ∈ box (2*t), F x ≤ 8 * ∑ x ∈ box t, F x := by
  let A := Finset.univ (α := Fin 3 → Fin 2)
  have hs : (∑ p ∈ A ×ˢ box t, F p.2) = 8 * ∑ x ∈ box t, F x := by
    simp [Finset.sum_product,A]
  rw [← hs]
  refine Finset.sum_le_sum_of_injOn (fun x => (parity x,halve x)) split_inj.injOn
    (Finset.image_subset_iff.mpr fun _ hx => Finset.mem_product.mpr
      ⟨Finset.mem_univ _,halve_mem hx⟩) (fun x _ => coordinate hF ?_) (fun _ _ _ => h₀ _)
  intro i
  change |x i / 2| ≤ |x i|
  rw [abs_le]
  rcases le_total 0 (x i) with hs'|hs'
  · rw [abs_of_nonneg hs']
    omega
  rw [abs_of_nonpos hs']
  omega

theorem susceptibility_double (hb : β ∈ Set.Ioc 0 betaChi) (t : ℕ) :
    X β (2*t) ≤ 8*X β t := by
  have h := Return.Active.of_mem hb
  exact sum_double h.magnetic_order h.twoPoint_nonneg t

theorem level_double (hb : β ∈ Set.Ioc 0 betaChi) (t : ℕ) :
    Weak.level β (2*t) ≤ Weak.level β t := by
  refine Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right
    (susceptibility_double hb t) (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul,Nat.cast_two,mul_pow,show (2:ℝ)^3 = 8 by norm_num]
  exact mul_div_mul_left _ _ (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval
end

/-! Eight corner boxes cover one dyadic enlargement. The original
root lies outside each smaller intact neighborhood, so no cost
for changing the graph at a random time is needed here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval

open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (response response_nonneg)
open Scaling.Thermal.Length StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Critical (mem_box_norm)
open Weak (level reach ghost)
open Filter

variable {V E J : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J]
    {G : NonGaussian.Bridge.Graph V E}
    {A : V → Prop} {B : J → V → Prop} {a₀ b : V} {q : V → ℝ}

theorem reach_union (hq : 0 ≤ q) (h : ∀ i, A i → ∃ j, B j i) :
    (reach G q a₀ b A).toReal ≤ ∑ j, (reach G q a₀ b (B j)).toReal := by
  simpa only [Finset.card_singleton,Nat.cast_one,one_mul] using
    Weak.Enlarge.count_hits (a := a₀) (b := b) G hq {()} Finset.univ B A (by
      intro w hw₀ hw
      obtain ⟨u,i,v,rfl,hi,hno,hu⟩ := hw.split
      obtain ⟨j,hj⟩ := h i hi
      refine ⟨fun _ => j,fun _ _ _ _ _ => Subsingleton.elim _ _,fun _ _ =>
        ⟨Finset.mem_univ _,?_⟩⟩
      clear hw hno hw₀
      induction u with
      | nil => exact Or.inl hj
      | cons x u ih =>
        have hx := List.forall_mem_cons.mp hu
        exact Or.inr ⟨hx.1,ih hx.2⟩)

abbrev Corner := Fin 3 → Bool

def offset (t : ℕ) (c : Corner) : Site := fun i => if c i then (t:ℤ) else -(t:ℤ)

theorem offset_mem (t : ℕ) (c : Corner) : offset t c ∈ box t := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  change -(t:ℤ) ≤ offset t c i ∧ offset t c i ≤ (t:ℤ)
  rw [offset]
  split <;> omega

variable {P : Side} {l t : ℕ} {o a : Cube P} {K : ℝ}

theorem covered (hp : 4*t < P.val) (ha : a ∈ ball (2*t) o) :
    ∃ c, a ∈ ball t (place o (offset t c)) := by
  let c : Corner := fun i => decide (0 ≤ position o a i)
  refine ⟨c,(shifted_ball (by omega : 2*(t+t) < P.val) (offset_mem t c)).mpr ?_⟩
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (mem_iff.mp ha) i)
  change -((2*t:ℕ):ℤ) ≤ position o a i ∧ position o a i ≤ ((2*t:ℕ):ℤ) at hi
  change -(t:ℤ) ≤ position o a i - offset t c i ∧ position o a i - offset t c i ≤ (t:ℤ)
  simp only [offset,c,decide_eq_true_eq]
  split <;> omega

theorem shift_sub (hp : 4*t < P.val) (o : Cube P) (c : Corner) (hl : 1 ≤ l) :
    ball (l*t) (place o (offset t c)) ⊆ ball (l*(2*t)) o := by
  have h₀ := mem_ball.mp (place_mem (by omega : 2*t < P.val) o (offset_mem t c))
  intro i hi
  refine mem_ball.mpr ((radius_tri i (place o (offset t c)) o).trans ?_)
  rw [show l*(2*t) = l*t+l*t by ring]
  exact add_le_add (mem_ball.mp hi) (h₀.trans (Nat.le_mul_of_pos_left _ hl))


theorem mean_shift (o a : Cube P) (q : Cube P → ℝ) (c : Corner) (t : ℕ) :
    Jump.mean (graph P) q (place (place o (offset t c))) (box (3*t)) a ≤
      8 * Jump.mean (graph P) q (place o) (box (3*(2*t))) a := by
  have h₀ : Jump.tile t (offset t c) ⊆ box (3*(2*t)) := by
    intro x hx
    exact mem_box_norm.mpr ((norm_le_norm_sub_add _ (offset t c)).trans
      ((add_le_add (mem_box_norm.mp (Jump.mem_tile.mp hx))
        (mem_box_norm.mp (offset_mem t c))).trans
          (by exact_mod_cast (show 3*t + t ≤ 3*(2*t) by omega))))
  have hc : ((box (3*(2*t))).card:ℝ) ≤ 8 * (box (3*t)).card := by
    rw [box_card,box_card]
    exact_mod_cast (Nat.pow_le_pow_left
      (show 2*(3*(2*t))+1 ≤ 2*(2*(3*t)+1) by omega) 3).trans_eq (by ring)
  have hpos (r : ℕ) : 0 < ((box r).card:ℝ) := by rw [box_card]; positivity
  let f := fun i => response (graph P) q a (place o i)
  have hf (x) : 0 ≤ f x := response_nonneg ..
  rw [← tile_mean,Jump.mean,Jump.mean,Jump.tile_card,← mul_div_assoc,
    div_le_div_iff₀ (hpos _) (hpos _)]
  have hs : ∑ i ∈ Jump.tile t (offset t c), f i ≤ ∑ i ∈ box (3*(2*t)), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg h₀ (fun _ _ _ => hf _)
  exact (mul_le_mul hs hc (by positivity) (Finset.sum_nonneg fun _ _ => hf _)).trans_eq
    (by unfold f; ring)

theorem enlarge (u : Uniform P K l t) (hl : 1 ≤ l) (hK : 0 ≤ K) (hp : 4*t < P.val) :
    Uniform P (64*K) l (2*t) := by
  intro o S hS q hq a ha h hh v hv hv' f hf hf' hcap
  let W := ghost (graph P) S hh
  let Q := Source.table q v
  let B (c : Corner) := Source.physical (fun i => i ∈ ball t (place o (offset t c)))
  let A := Source.physical (fun i => i ∈ ball (2*t) o)
  have hm : ∀ i, A i → ∃ c, B c i := by
    rintro (_ | i) hi
    · exact hi.elim
    exact covered hp hi
  have hu := reach_union (G := W) (a₀ := some a) (b := none)
    (Source.table_nonneg hq.1 hv.le) hm
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have he := level_double hβ t
  have ht : level betaChi (2*t)^2 ≤ level betaChi t^2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) he _
  refine (mul_le_mul hu ht (sq_nonneg _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  let m := Jump.mean (graph P) q (place o) (box (3*(2*t))) a
  refine le_trans (b := ∑ _ : Corner, K*(8*m)*f) (Finset.sum_le_sum ?_) ?_
  · intro c _
    have h₀ := shift_sub hp o c hl
    have h₁ := shift_sub hp o c (by decide : 1 ≤ 3)
    have hs := u _ _ (hS.mono_right h₀) q
      ⟨hq.1,hq.2.1,fun i hi => hq.2.2 _ (h₀ hi)⟩ a (fun h => ha (h₀ h))
      h hh v hv hv' f hf
      (hf'.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)))
      (fun x hx => hcap x (h₁ hx))
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mean_shift o a q c t) hK) hf.le)
  have hc : Fintype.card Corner = 8 := by simp [Corner]
  rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
  change ((8:ℕ):ℝ)*(K*(8*m)*f) ≤ 64*K*m*f
  norm_num
  exact le_of_eq (by ring)

theorem price_double (hl : 1 ≤ l) (t : ℕ) : price l (2*t) ≤ 128 * price l t := by
  have hh := price_ge hl t
  have h₀ : 1 ≤ 64 * (2 * price l t) := by linarith only [hh]
  rw [show (128:ℝ) * price l t = 64 * (2 * price l t) by ring,← max_eq_right h₀]
  refine price_le ?_
  filter_upwards [twice hl t, StatisticalMechanics.Susceptibility.Kernel.tendsto_side.eventually
    (eventually_gt_atTop (4*t))] with P htest hP
  exact enlarge htest hl (by positivity) hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval
