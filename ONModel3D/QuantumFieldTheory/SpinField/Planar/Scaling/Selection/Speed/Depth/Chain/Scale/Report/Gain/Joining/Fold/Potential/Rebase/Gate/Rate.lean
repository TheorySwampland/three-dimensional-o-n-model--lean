module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.BoxPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Bias
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Align
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Transport the projected insertion through the common likelihood cutoff and recover its true visit-scale price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Gate

section

open Filter Finset Asymptotics Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet (PositiveScale window depth)
open Meet.Green (Slow)
open Meet.Taylor (slow_const slow_of_poly slow_pow slow_add)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
  (relative slow_cancel effort box_price)
open Actual.Residual (unitScale unit_positive absorb_nat)
open Real (exp)
open scoped Classical

variable {l : Filter ℕ} {w a y : ℕ → ℝ} {n q k u : ℕ} {C d : ℝ}

section

theorem polynomial (hy : PositiveScale l y) (ht : window w =O[l] window y)
    (hC : 0 ≤ C) (q d n : ℕ) :
    ∀ᶠ s in l, ∀ u : ℕ, (u:ℝ) ≤ window w s^q →
      C*(1+(u:ℝ))^d*y s^(n+1) ≤ y s^n := by
  have hu : Slow l y (fun s => window w s^q) := slow_of_poly hy (ht.pow q)
  have hf := (slow_const hy C).mul (slow_pow hy (slow_add (slow_const hy 1) hu) d)
  filter_upwards [hy.pos,slow_cancel hy hf] with s hp hv u hu
  rw [pow_succ' (y s) n,← mul_assoc]
  refine mul_le_of_le_one_left (pow_pos hp _).le (le_trans ?_ hv)
  rw [mul_comm _ (y s)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hu _) d) hC) hp.le

theorem exponential (hw : PositiveScale l w) (hy : PositiveScale l y)
    (he : ∀ᶠ s in l, w s ≤ y s) (hd : 0 < d) (n : ℕ) :
    ∀ᶠ s in l, ∀ u : ℕ, window w s^2 ≤ u → 2*1*exp (-(d*u)) ≤ y s^n := by
  obtain ⟨L,_,_,ht⟩ := Variation.choose_radius hy hd one_pos two_pos n
  filter_upwards [ht,hw.pos,he,hy.upper_depth L,hw.window_top.eventually_ge_atTop (L+1:ℝ)]
    with s hs hp he hL hW u hu
  have hi : window y s ≤ window w s := sub_le_sub_left (Real.log_le_log hp he) _
  have hm : (depth y L s:ℝ) ≤ u := by
    refine hL.trans (le_trans ?_ hu)
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
      (mul_le_mul_of_nonneg_right hW ((by positivity : (0:ℝ) ≤ L+1).trans hW))
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hm hd.le))) zero_le_two).trans hs.2

theorem payment (hw : PositiveScale l w) (ha : PositiveScale l a) (h : a =O[l] w) (n : ℕ) :
    ∀ᶠ s in l, 2*unitScale a s^effort n ≤ w s^n := by
  filter_upwards [box_price hw ha h n 1 0 0] with s hs
  simpa only [pow_zero,mul_one] using hs 0 (Nat.zero_le _)

end

section

open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Actual.Whitney.Dual (gate lost distance_flip)
open Actual.Update (Layers)
open Actual.Reverse (normAt Test)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P Q : ℕ → Letters A} {F : ℕ → Layers A}
    (hp : ∀ s L x, 0 < entries (P s) L x) (hq : ∀ s L x, 0 < entries (Q s) L x)
    (hP : ∀ s, Homogeneous (P s)) (hQ : ∀ s, Homogeneous (Q s))
    (hne : ∀ J ≥ (2:ℕ), ∃ b : ℕ, ∀ᶠ s in l,
      Chain.Scale.Report.distance J b (P s) (Q s) ≤ y s)

include hp hq hP hQ hne in
set_option maxHeartbeats 1700000 in
theorem through (hw : PositiveScale l w) (hy : PositiveScale l y)
    (ht : window w =O[l] window y) (he : ∀ᶠ s in l, w s ≤ y s)
    (hd : 0 < d) (hf : ∀ᶠ s in l, Decays (P s) 4 d 1 (F s)) (q n : ℕ) :
    ∀ᶠ s in l, ∀ u : ℕ, window w s^2 ≤ u → (u:ℝ) ≤ window w s^q →
      NormLE (Q s) 2 (4*y s^n)
        (Change.through (hp s) (Q s) u (summed (P s) (F s)) -
          summed (Q s) (sharpen (P s) (Q s) (F s))) := by
  let J := (n+1)*2
  obtain ⟨b,hb⟩ := hne (2*J) (by unfold J;omega)
  have h₀ := polynomial hy ht (by positivity : (0:ℝ) ≤ 4*3^J) q (b*(n+1)+1) n
  filter_upwards [hb,hf,hw.large,exponential hw hy he hd n,h₀,hy.pos]
    with s hb hf hw he h₀ hs u hu hv
  have h₁ : 1 ≤ u := Nat.one_le_cast.mp ((one_le_pow₀ hw).trans hu)
  let t := u-1
  have hn : 1+t = u := by unfold t;omega
  have hz : (0 : Site) ∈ box 1 := by rw [Critical.mem_box_norm];simp
  have hh := Change.crop_norm (hp s) (hq s) (hP s) (hQ s) hd hf (k := 2) (by decide)
    (Nat.succ_pos n) hb hz hn.le
  have hi : ((t+1:ℕ):ℝ) ≤ 1+(u:ℝ) := by
    rw [show t+1 = u by omega]
    exact le_add_of_nonneg_left zero_le_one
  have hx := Change.crop_pass (hp s) (hq s) (hP s) (hQ s) (k := 2) le_rfl hd
    (hf.mono (by decide) le_rfl le_rfl) hz hn (he u hu) (hh.trans (le_trans ?_ (h₀ u hv)))
  · simpa only [Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply] using hx
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi (by positivity)) zero_le_one) (by positivity)).trans_eq ?_
  rw [mul_pow,← pow_mul,pow_succ (1+(u:ℝ))]
  simp only [J,Nat.succ_eq_add_one]
  ring

include hq hne in
theorem discarded (hw : PositiveScale l w) (ha : PositiveScale l a) (h : a =O[l] w)
    (he : y = unitScale a) (q M : ℕ) :
    ∀ᶠ s in l, ∀ u : ℕ, (u:ℝ) ≤ window w s^q → ∀ v : Test A u,
      (∀ z, |v z| ≤ (w s)⁻¹) →
      normAt (Q s) 2 (gate (P s) (Q s) u v - v) ≤ w s^M := by
  subst y
  let n := effort (M+1)
  obtain ⟨b,hb⟩ := hne ((n+1)*2) (by omega)
  have ht := polynomial (unit_positive ha) (relative hw ha h)
    (by positivity : (0:ℝ) ≤ 3^(n+1)) q (b*(n+1)) n
  filter_upwards [hb,ht,hw.pos,payment hw ha h (M+1)] with s hb ht hs hr u hu v hv
  rw [distance_flip] at hb
  refine (lost (hq s) (by decide : 0 < 2) (Nat.succ_pos n) hb (inv_pos.mpr hs).le hv).trans ?_
  rw [inv_mul_le_iff₀ hs,← pow_succ']
  refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (ht u hu)) zero_le_two).trans hr
  rw [mul_pow,mul_pow,← pow_mul,mul_assoc]

end

section

open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Actual.Whitney.Dual (gate lost distance_flip)
open Actual.Update (Layers)
open Actual.Reverse (normAt Test)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P Q : ℕ → Letters A} {F : ℕ → Layers A}
    (hp : ∀ s L x, 0 < entries (P s) L x) (hq : ∀ s L x, 0 < entries (Q s) L x)
    (hP : ∀ s, Homogeneous (P s)) (hQ : ∀ s, Homogeneous (Q s))
    (hne : ∀ J ≥ (2:ℕ), ∃ b : ℕ, ∀ᶠ s in l,
      Chain.Scale.Report.distance J b (P s) (Q s) ≤ y s)

open Center (observe)
open Actual.Reverse (normAt_two)
variable {p z : Letters A} {X : Hilbert p} {Y Z T : Hilbert z} {t D b : ℝ}
    {V W : Test A u}

theorem through_observe (hp : ∀ L x, 0 < entries p L x) (hz : ∀ L x, 0 < entries z L x)
    (X : Hilbert p) (u : ℕ) :
    observe hz u (Change.through hp z u X) = gate p z u (observe hp u X) := by
  funext v
  exact (Hilbert.sample z hz).average_expand (Subset.refl _) (gate p z u (observe hp u X)) v

theorem opposite (hp : ∀ L x, 0 < entries p L x) (hz : ∀ L x, 0 < entries z L x)
    (he : NormLE z 2 (4*D) (Change.through hp z u X - T))
    (hg : NormLE z 2 D (Z-Y)) (hc : T-Z = b • (Hilbert.tests z).one) :
    normAt z 2 (observe hz u Y + b • 1 - gate p z u (observe hp u X)) ≤ 5*D := by
  have hh : NormLE z 2 (5*D) (Y+b • (Hilbert.tests z).one-Change.through hp z u X) := by
    rw [← hc]
    convert (he.reverse.add hg.reverse (by decide)).mono (M := 5*D) (le_of_eq (by ring)) using 1
    abel
  have hr := Cell.observe_bound hz (by decide) hh u
  rwa [map_sub,map_add,map_smul,Center.observe_one,through_observe] at hr

theorem divide (ht : 0 < t)
    (he : normAt z 2 (t • W+b • 1-gate p z u (t • V)) ≤ D) :
    normAt z 2 (W+(t⁻¹*b) • 1 - gate p z u V) ≤ t⁻¹*D := by
  have hw : t • W+b • 1-gate p z u (t • V) =
      t • (W+(t⁻¹*b) • 1 - gate p z u V) := by
    rw [map_smul,smul_sub,smul_add,smul_smul,mul_inv_cancel_left₀ ht.ne']
  rw [hw,normAt_two,← Meet.Correction.expand_apply,map_smul,norm_smul,Real.norm_of_nonneg ht.le,
    Meet.Correction.expand_apply] at he
  rwa [normAt_two,le_inv_mul_iff₀ ht]

end

end

section

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory NonGaussian
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects Route zeroMean zeroMean_decays
  zeroMean_sum zeroMean_mean sharpen_decays decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule NormLE slim_layers)
open Actual.Update (Layers Invariant)
open Actual.Update.Ring (Step input input_le input_two)
open Actual.Residual (slice after Rep scale_slice time_limit next_slice absorb_nat)
open Actual.Overlap (Setting)
open Actual.Stream (fieldError)
open Actual.Whitney (column)
open Actual.Physical (Centered)
open Exact (Local Paired Normal Evolves)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ s, Lower (p s) κ} {hq : ∀ s, Lower (q s) κ}
    {hh : ∀ i, Homogeneous (q i)} {hhp : ∀ i, Homogeneous (p i)}
    {H V P U T : Time → Layers A} {k n j : ℕ} {B : ℝ}

open Asymptotics
open Actual.Whitney.Dual (gate)
open Actual.Reverse (normAt)
open Actual.Residual (on_slice unitScale unit_positive)
open Center (observe)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (relative effort)

variable {w a : ℕ → ℝ} {M L : ℕ}
local notation "pt" => (fun s : ℕ => (s,(0:ℤ)))

section

theorem center (hy : PositiveScale l y) {P : Time → Prop}
    (h : ∀ᶠ s in slice l y 1, P s) : ∀ᶠ s in l, P (s,0) := by
  filter_upwards [on_slice.mp h,hy.large] with s h hs
  exact h 0 (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using zero_le_one.trans hs)

omit [Nonempty A] in
theorem charge (hy : PositiveScale l y) (hu : Local l y q 6 U) (hv : Local l y q 6 V)
    (h : Local l y q n (U-V)) :
    ∀ᶠ s in l, NormLE (q (s,0)) 2 (y s^n)
      (summed (q (s,0)) (U (s,0)) - summed (q (s,0)) (V (s,0))) := by
  obtain ⟨d,hd,ht⟩ := h 2 le_rfl 1 one_pos
  filter_upwards [center hy ht,center hy (hu.summed hv one_pos)] with s ht he
  rw [← he]
  exact Cell.field_bound (k := 1) le_rfl hd ⟨_,ht,rfl⟩

omit [Nonempty A] in
theorem bias (hy : PositiveScale l y) (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (hq : ∀ i, Lower (q i) κ) (hu : Local l y p 7 U) :
    ∀ᶠ s in l, ∃ b : ℝ,
      summed (q (s,0)) (moved p q U (s,0)) - summed (q (s,0)) (Rebase.fixed hκ hq (moved p q U) (s,0)) =
        b • (Hilbert.tests (q (s,0))).one := by
  obtain ⟨d,hd,ht⟩ := (moved_local hκ hp hq hy hu) 2 le_rfl 1 one_pos
  filter_upwards [center hy ht] with s ht
  exact Change.adjust_constant (positive (hq (s,0)) hκ) hd ht

omit [Nonempty A] in
theorem point (hw : PositiveScale l w) (hy : PositiveScale l y)
    (ht : window w =O[l] window y) (he : ∀ᶠ s in l, w s ≤ y s)
    (hκ : 0 < κ) (hp : ∀ s, Lower (p s) κ) (hq : ∀ s, Lower (q s) κ)
    (hP : ∀ s, Homogeneous (p s)) (hQ : ∀ s, Homogeneous (q s))
    (hne : Near l y p q) (hu : Local l y p 7 U) (hv : Local l y q 6 V)
    (h : Local l y q n (Rebase.fixed hκ hq (moved p q U)-V)) (L : ℕ) :
    ∀ᶠ s in l, ∃ b : ℝ, ∀ u : ℕ, window w s^2 ≤ u → (u:ℝ) ≤ window w s^L →
      normAt (q (s,0)) 2 (observe (positive (hq (s,0)) hκ) u (summed (q (s,0)) (V (s,0))) +
        b • 1 - gate (p (s,0)) (q (s,0)) u
          (observe (positive (hp (s,0)) hκ) u (summed (p (s,0)) (U (s,0))))) ≤ 5*y s^n := by
  obtain ⟨d,hd,hf⟩ := room hu hy (by decide : 2 ≤ 4) one_pos
  have hn (a : ℕ) (ha : 2 ≤ a) :
      ∃ e, ∀ᶠ s in l, Chain.Scale.Report.distance a e (p (s,0)) (q (s,0)) ≤ y s := by
    obtain ⟨e,h⟩ := hne a ha 1 one_pos
    exact ⟨e,center hy h⟩
  have hm := through (P := p ∘ pt) (Q := q ∘ pt) (F := U ∘ pt)
    (fun s => positive (hp (s,0)) hκ) (fun s => positive (hq (s,0)) hκ)
    (fun s => hP (s,0)) (fun s => hQ (s,0)) hn hw hy ht he hd (center hy hf) L n
  filter_upwards [hm,bias hy hκ hp hq hu,charge hy (fixed_local hp hy hu) hv h]
    with s hm hb hs
  obtain ⟨b,hb⟩ := hb
  exact ⟨b,fun u h₁ h₂ => opposite _ _ (hm u h₁ h₂) hs hb⟩

end

section

open Actual.Reverse (Test)

def budget (M : ℕ) := effort M+9

theorem room_scale (ha : PositiveScale l a) (he : ∀ᶠ s in l, w s ≤ a s) :
    ∀ᶠ s in l, w s ≤ unitScale a s := by
  filter_upwards [ha.pos,ha.zero.eventually_le_const one_pos,he] with s hp hs h
  refine h.trans ?_
  have hx := Real.rpow_le_rpow_of_exponent_ge hp hs (show (1:ℝ)/64 ≤ 1 by norm_num)
  rwa [Real.rpow_one] at hx

theorem allow (hw : PositiveScale l w) (ha : PositiveScale l a) (ht : a =O[l] w) (M : ℕ) :
    ∀ᶠ s in l, (unitScale a s^8)⁻¹ * (5*unitScale a s^budget M) ≤ w s^M := by
  have hy := unit_positive ha
  filter_upwards [hy.pos,payment hw ha ht M,absorb_nat hy (by decide : 0 < 1) 5]
    with s hp hs h
  rw [pow_zero,pow_one] at h
  rw [budget,show effort M+9 = 8+(1+effort M) by omega,pow_add,
    mul_left_comm (5:ℝ),inv_mul_cancel_left₀ (pow_pos hp _).ne',pow_add,pow_one,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (h.trans one_le_two) (pow_pos hp _).le).trans hs

omit [Nonempty A] in
theorem uniform (hw : PositiveScale l w) (ha : PositiveScale l a)
    (ht : a =O[l] w) (he : ∀ᶠ s in l, w s ≤ a s) (hy : y = unitScale a)
    (hκ : 0 < κ) (hp : ∀ s, Lower (p s) κ) (hq : ∀ s, Lower (q s) κ)
    (hP : ∀ s, Homogeneous (p s)) (hQ : ∀ s, Homogeneous (q s))
    (hne : Near l y p q) (hu : Local l y p 7 U) (hv : Local l y q 6 V)
    (h : Local l y q (budget M) (Rebase.fixed hκ hq (moved p q U)-V)) (L : ℕ)
    {X Y : ℕ → ∀ u, Test A u}
    (hx : ∀ᶠ s in l, ∀ u, observe (positive (hp (s,0)) hκ) u (summed (p (s,0)) (U (s,0))) =
      y s^8 • X s u)
    (hy' : ∀ᶠ s in l, ∀ u, observe (positive (hq (s,0)) hκ) u (summed (q (s,0)) (V (s,0))) =
      y s^8 • Y s u) :
    ∀ᶠ s in l, ∃ b : ℝ, ∀ u : ℕ, window w s^2 ≤ u → (u:ℝ) ≤ window w s^L →
      normAt (q (s,0)) 2 (Y s u + b • 1 - gate (p (s,0)) (q (s,0)) u (X s u)) ≤ w s^M := by
  subst y
  have h₀ := point hw (unit_positive ha) (relative hw ha ht)
    (room_scale ha he) hκ hp hq hP hQ hne hu hv h L
  filter_upwards [h₀,hx,hy',allow hw ha ht M,(unit_positive ha).pos] with s h₀ hx hy ht hp₀
  obtain ⟨b,hb⟩ := h₀
  refine ⟨(unitScale a s^8)⁻¹*b,fun u h₁ h₂ => ?_⟩
  have hi := hb u h₁ h₂
  rw [hx,hy] at hi
  exact (divide (pow_pos hp₀ 8) hi).trans ht

end

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Gate
end
