module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Down
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Complete the square and retain a lower bound on the radius.
Consequently every turned boundary is a removable seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Real Metric
open Refined.Cell (Seam circle disk rim_inter rim_union)

namespace Curve

variable {c : Curve} {r : ℝ}

theorem Good.circular (h : c.Good r) : CircleOn c.lower univ r := by
  let o : ℂ := ⟨-c.p/(2*c.q),1/(2*c.q)⟩
  let B := (c.p^2+1-4*c.q*c.u)/(4*c.q^2)
  have hq := h.curved
  have hd : r^2 ≤ B := by
    unfold B
    rw [le_div_iff₀ (by positivity)]
    have ht := mul_le_mul h.curvature h.offset (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at ht
    have hs := pow_le_pow_left₀ (abs_nonneg _) h.curvature 2
    rw [sq_abs] at hs
    have hm := mul_le_mul (pow_le_pow_left₀ h.scale.1.le h.scale.2 2) hs
      (sq_nonneg _) (by positivity)
    linarith only [hm,(abs_le.mp ht).2,h.scale.2,sq_nonneg c.p]
  have hu := Real.sq_sqrt ((sq_nonneg r).trans hd)
  have hr : r ≤ √B := (sq_le_sq₀ h.scale.1.le (Real.sqrt_nonneg _)).mp (hd.trans_eq hu.symm)
  have he (z : ℂ) :
      c.q*‖z‖^2 + c.p*z.re + c.u - z.im = c.q*(dist z o ^ 2 - (√B)^2) := by
    rw [hu,dist_eq_norm]
    simp only [o,B,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im]
    field_simp
    ring
  refine ⟨o,√B,hr,?_⟩
  rw [inter_univ,inter_univ,inter_univ]
  rcases lt_or_gt_of_ne hq with ht|ht
  · left
    ext z
    change 0 < c.q*‖z‖^2 + c.p*z.re + c.u - z.im ↔ _
    rw [he,← neg_mul_neg c.q,neg_sub,mul_pos_iff_of_pos_left (neg_pos.mpr ht),sub_pos,sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _),mem_ball]
  right
  ext z
  change 0 < c.q*‖z‖^2 + c.p*z.re + c.u - z.im ↔ _
  rw [he,mul_pos_iff_of_pos_left ht,sub_pos,sq_lt_sq₀ (Real.sqrt_nonneg _) dist_nonneg,
    mem_compl_iff,mem_closedBall,not_le]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {f : Fin 4 → Curve} {D : Set ℂ}

theorem Pattern.rim (p : Pattern f D) (h : ∀ i, (f i).Good r) (m : Seamless M)
    (l : ℝ) : Seam M (frontier (swing D l)) := by
  induction p with
  | leaf i =>
    obtain ⟨o,R,hR,he⟩ := (h i).circular.swing (l := l) (A := univ) (fun _ _ => mem_univ _)
    have hr := (h i).scale.1.trans_le hR
    simp only [inter_univ] at he
    rcases he with he|he
    · rw [he]
      exact disk m _ hr
    rw [he,frontier_compl,frontier_closedBall _ hr.ne']
    exact circle m _ hr
  | sup _ _ hi hj => exact rim_union m hi hj
  | inf _ _ hi hj => exact rim_inter m hi hj

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! A shoulder which misses the projected junctions lives on one
support. The far end and the pivot are specified separately. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric
open Strong.Hinge (arc)

namespace Curve

variable {c : Fin 4 → Curve} {D : Set ℂ} {t a e r s b : ℝ} {J : Finset ℝ}

def span (t a e : ℝ) := {x : ℝ | e*(x-t) ∈ Ioo (10*a) (20*a)}

theorem cell_margin (ht : t ∈ Ioc 0 r) (ha : a ∈ Icc (t/10^12) (t/10^6))
    (he : |e| = 1) (hc : clear J t a) : Cell (span t a e) r J := by
  have hp : 0 < a := by linarith only [ht.1,ha.1]
  constructor
  · intro x hx
    have hh : |x-t| = e*(x-t) := by
      rw [← one_mul |x-t|,← he,← abs_mul,abs_of_pos (by linarith only [hx.1,hp] :
        0 < e*(x-t))]
    have hs : |x| ≤ |x-t|+t := by
      simpa only [sub_add_cancel,abs_of_pos ht.1] using abs_add_le (x-t) t
    exact ⟨by linarith only [hs,hh,hx.2,ht.1,ht.2,ha.2],fun h =>
      hc x h (by rw [hh]; exact hx)⟩
  intro x hx y hy z hz
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with he|he
  · subst e
    exact ⟨by linarith only [hx.1,hz.1],by linarith only [hy.2,hz.2]⟩
  subst e
  exact ⟨by linarith only [hy.1,hz.2],by linarith only [hx.2,hz.1]⟩

theorem pivot_circle (hr : r ∈ Ioc (0:ℝ) (1/10^22)) (hb : |b| ≤ 11)
    (hn : b ≠ 0) : CircleOn (arc (axis 0) b) univ r := by
  let g : Curve := ⟨b/2,0,0⟩
  have hh : g.Good r := by
    refine ⟨hr,?_,?_,?_,?_⟩
    · change |b/2| ≤ 100
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [hb]
    · change |(0:ℝ)| ≤ 1/10^18
      norm_num
    · change |(0:ℝ)| ≤ r/100
      rw [abs_zero]
      exact div_nonneg hr.1.le (by norm_num)
    exact div_ne_zero hn two_ne_zero
  have he : arc (axis 0) b = g.lower := by
    ext z
    rw [lower_iff,level,neg_zero,spin_zero]
    change _ ↔ 0 < b/2*‖z‖^2 + 0*z.re + 0 - z.im
    ring_nf
  rw [he]
  exact hh.circular

theorem Pattern.pieces (p : Pattern c D) (h : ∀ i, (c i).Good r)
    (hs : 0 < s) (hb : |b| ≤ 11) (hn : b ≠ 0)
    (h₁ : D ∩ ball 0 (2*s) = arc (axis 0) b ∩ ball 0 (2*s))
    (h₂ : ∃ i, D ∩ sides r (r/10000) (-1) = (c i).lower ∩ sides r (r/10000) (-1)) :
    Pieces D r s := by
  constructor
  · obtain ⟨i,hi⟩ := h₂
    unfold CircleOn
    rw [hi]
    exact (h i).circular.restrict (subset_univ _)
  · refine CircleOn.restrict (N := ball 0 s) (U := ball 0 (2*s)) ?_
      (ball_subset_ball (by linarith only [hs]))
    unfold CircleOn
    rw [h₁]
    exact (pivot_circle (h 0).scale hb hn).restrict (subset_univ _)
  obtain ⟨J,hJ,hj⟩ := partition h
  refine ⟨J,hJ.trans_lt (by norm_num),?_⟩
  intro t ht a ha hc e he
  have ht' : t ∈ Ioc 0 r := ⟨ht.1,by linarith only [ht.2,(h 0).scale.1]⟩
  obtain ⟨i,hi⟩ := p.select h hj (cell_margin ht' ha he hc)
  have hh : D ∩ margin t a e = (c i).lower ∩ margin t a e := by
    ext z
    rw [mem_inter_iff,mem_inter_iff]
    exact and_congr_left fun hz => hi z hz.1 (by linarith only [hz.2,ha.2,ht'.1,ht'.2])
  unfold CircleOn
  rw [hh]
  exact (h i).circular.restrict (subset_univ _)

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! Check all graph and seam requirements of a pivot directly from
its four supports. Only its observation and its two end neighborhoods
remain specific to the geometry of the reading. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric Biarc
open Strong.Hinge (arc Paid)
open Refined.Cell (Seam rim_inter)

namespace Curve

variable {c : Fin 4 → Curve} {A : Set ℂ} {r l s b d g u : ℝ}

theorem origin (hb : |b| ≤ 11) (hs : 0 < s)
    (h : A ∩ ball 0 (2*s) = arc (axis 0) b ∩ ball 0 (2*s)) :
    (0:ℂ) ∉ A ∧ (0:ℂ) ∈ closure A := by
  have h₀ : level b 0 0 = 0 := by simp [level,spin_zero]
  constructor
  · intro hz
    have hh := h.subset ⟨hz,mem_ball_self (by positivity)⟩
    exact h₀.not_gt (lower_iff.mp hh.1)
  have hi : (0:ℂ) ∈ closure (arc (axis 0) b) := by
    by_contra hn
    have hh := near_complement hb (t := 0) ⟨le_rfl,by norm_num⟩
      (by norm_num : ‖(0:ℂ)‖ ≤ 1/100) hn
    exact h₀.not_lt (upper_iff.mp hh)
  have hh : (0:ℂ) ∈ closure (ball 0 (2*s) ∩ arc (axis 0) b) :=
    isOpen_ball.inter_closure ⟨mem_ball_self (by positivity),hi⟩
  rw [inter_comm,← h] at hh
  exact closure_mono inter_subset_left hh

theorem Pattern.high_low (p : Pattern c A) (h : ∀ i, (c i).Good r)
    (hn : (0:ℂ) ∉ A) (hc : (0:ℂ) ∈ closure A) :
    (∀ z ∈ A, ‖z‖ < 2*r → 10^16*z.im ≤ ‖z‖) ∧
    (∀ z ∉ A, ‖z‖ < 2*r → -‖z‖ ≤ 10^16*z.im) := by
  have hr : 0 < 2*r := mul_pos two_pos (h 0).scale.1
  constructor
  · intro z hz hu
    simpa only [Complex.zero_im,sub_zero] using
      p.slope h hz hn hu (by rwa [norm_zero])
  intro z hz hu
  have hh : (0:ℂ) ∈ closure (ball 0 (2*r) ∩ A) :=
    isOpen_ball.inter_closure ⟨mem_ball_self hr,hc⟩
  have hi : 10^16*((0:ℂ).im-z.im) ≤ ‖(0:ℂ)-z‖ :=
    closure_minimal
      (show ball 0 (2*r) ∩ A ⊆ {x : ℂ | 10^16*(x.im-z.im) ≤ ‖x-z‖} from
        fun x hx => p.slope h hx.2 hz (mem_ball_zero_iff.mp hx.1) hu)
      (isClosed_le (by fun_prop) (by fun_prop)) hh
  rw [Complex.zero_im,zero_sub,zero_sub,norm_neg] at hi
  linarith only [hi]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H} {f : Frame} {D Y : Set Space}

theorem Pattern.pilot (p : Pattern c (chart f ⁻¹' D)) (h : ∀ i, (c i).Good r)
    (m : Seamless M) (hf : -(3/4:ℝ) ≤ f.base 0) (hy : Local f Y)
    (ht : l ∈ Icc (0:ℝ) (1/10^16)) (hs : s ∈ Ioc 0 r)
    (hg : 0 < g) (hg' : 10000000*g ≤ s)
    (hb : |b| ≤ 11) (hn : b ≠ 0)
    (h₁ : (chart f ⁻¹' D) ∩ ball 0 (2*s) = arc (axis 0) b ∩ ball 0 (2*s))
    (h₂ : ∃ i, (chart f ⁻¹' D) ∩ sides r (r/10000) (-1) =
      (c i).lower ∩ sides r (r/10000) (-1))
    (hd : d ∈ Ioc 0 (l/4)) (ha : Disjoint (chart f ⁻¹' Y) (ball 0 (2*s)))
    (hw : Band (chart f ⁻¹' D) (chart f ⁻¹' Y) r d)
    (hp : Paid x M (s/2) (4*g) (-b) u) :
    Pilot x M f D Y r l s g b d u := by
  obtain ⟨hz,hz'⟩ := origin hb hs.1 h₁
  obtain ⟨hi,hj⟩ := p.high_low h hz hz'
  have hr := (h 0).scale
  have hh (z : ℂ) (hu : ‖z‖ < r) : ‖z‖ < 2*r := by linarith only [hu,hr.1]
  refine ⟨hf,hy,⟨⟨hr.1,by linarith only [hr.2]⟩,ht.2,hi,hj,fun _ => corridor_room hs.1,
      corridor_pivot hs,hs,p.pieces h hs.1 hb hn h₁ h₂⟩,?_,?_,
    rim_inter m (p.rim h m l) (Refined.Cell.disk m _ hr.1),hw,
    ⟨ht.1,by linarith only [ht.2]⟩,hd.1,hd.2,hb,hg,hg',h₁,ha,hp⟩
  · constructor
    · intro z hu hn'
      linarith only [hj z hn' (hh z hu),norm_nonneg z]
    · intro z hu hn'
      linarith only [hi z hn' (hh z hu),norm_nonneg z]
    intro z hu hn' w hv hn''
    linarith only [p.slope h hn' hn'' (hh z hu) (hh w hv),norm_nonneg (z-w)]
  simpa only [swing_zero] using p.rim h m 0

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
