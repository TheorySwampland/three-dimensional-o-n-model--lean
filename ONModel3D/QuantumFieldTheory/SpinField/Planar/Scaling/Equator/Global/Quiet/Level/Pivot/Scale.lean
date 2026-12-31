module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On either side of the moving readout the original or turned
graph is a shallow circle. Check the two transverse heights and the
slope on its closed arc without choosing a parametrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Set Real
open Strong.Edge (band side coord Shoulder)
open Strong.Taper (real_re real_im frontier_local)

variable {D N W : Set ℂ} {r l s g t a e : ℝ} {z y o : ℂ}

def sides (t a e : ℝ) :=
  {z : ℂ | e*(z.re-t) ∈ Ioo (11*a) (19*a) ∧ |z.im| < 4*a}

def CircleOn (D U : Set ℂ) (r : ℝ) : Prop :=
  ∃ o : ℂ, ∃ R : ℝ, r ≤ R ∧
    (D ∩ U = ball o R ∩ U ∨ D ∩ U = (closedBall o R)ᶜ ∩ U)

theorem CircleOn.restrict {U : Set ℂ} (h : CircleOn D U r) (hn : N ⊆ U) :
    CircleOn D N r := by
  obtain ⟨o,R,hr,hg⟩ := h
  have hc (A : Set ℂ) (he : D ∩ U = A ∩ U) : D ∩ N = A ∩ N := by
    rw [← inter_eq_self_of_subset_right hn,← inter_assoc,he,inter_assoc,
      inter_eq_self_of_subset_right hn]
  exact ⟨o,R,hr,hg.imp (hc _) (hc _)⟩

theorem sides_open (t a e : ℝ) : IsOpen (sides t a e) := by
  exact (isOpen_Ioo.preimage (continuous_const.mul (Complex.continuous_re.sub continuous_const))).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem sides_band (ha : 0 < a) : band (t:ℂ) 1 a e ⊆ sides t a e := by
  intro z hz
  have hx := hz.1
  have hy := hz.2
  rw [real_re,Complex.ofReal_re] at hx
  rw [real_im (Complex.ofReal_im _)] at hy
  exact ⟨⟨by linarith only [hx.1,ha],by linarith only [hx.2,ha]⟩,
    by linarith only [hy,ha]⟩

theorem sides_norm (ht : 0 ≤ t) (he : |e| = 1) (hz : z ∈ sides t a e) :
    ‖z‖ < t+24*a := by
  have hh : 0 < a := by linarith only [hz.1.1,hz.1.2]
  have hx : |z.re-t| < 19*a := by
    rw [← one_mul |z.re-t|,← he,← abs_mul,abs_of_pos (by linarith only [hz.1.1,hh] :
      0 < e*(z.re-t))]
    exact hz.1.2
  have hi : |z.re| ≤ |z.re-t|+t := by
    simpa only [sub_add_cancel,abs_of_nonneg ht] using abs_add_le (z.re-t) t
  linarith only [Complex.norm_le_abs_re_add_abs_im z,hi,hx,hz.2,hh]

structure Slope (D : Set ℂ) (r : ℝ) : Prop where
  opened : IsOpen D
  bound : ∀ z ∈ D, ∀ y ∉ D, ‖z‖ < r → ‖y‖ < r → z.im-y.im ≤ ‖z-y‖/3

theorem Shallow.tilted (h : Shallow D r) (ho : IsOpen D) (ht : t ∈ short) :
    Slope (swing D t) r := by
  refine ⟨swing_open ho t,?_⟩
  intro z hz y hy h₁ h₂
  have hi := h.slope (spin (-t) z) (by rwa [spin_norm]) hz (spin (-t) y)
    (by rwa [spin_norm]) hy
  have he : spin (-t) z - spin (-t) y = spin (-t) (z-y) := by simp only [spin,mul_sub]
  rw [he,spin_norm] at hi
  have hu := (abs_le.mp (spin_delta_im (-t) (z-y))).1
  rw [← he,Complex.sub_im,Complex.sub_im,abs_neg,abs_of_nonneg ht.1] at hu
  linarith only [hi,hu,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (z-y)),norm_nonneg (z-y)]

theorem Slope.difference (h : Slope D r) (hz : z ∈ frontier D) (hy : y ∈ frontier D)
    (hz' : ‖z‖ < r) (hy' : ‖y‖ < r) : z.im-y.im ≤ ‖z-y‖/3 := by
  have hn : y ∉ D := fun hh => hy.2 (by rw [h.opened.interior_eq]; exact hh)
  have hc : z ∈ closure (ball 0 r ∩ D) := isOpen_ball.inter_closure
    ⟨mem_ball_zero_iff.mpr hz',hz.1⟩
  exact closure_minimal
    (show ball 0 r ∩ D ⊆ {x : ℂ | x.im-y.im ≤ ‖x-y‖/3} from
      fun x hx => h.bound x hx.2 y hn (mem_ball_zero_iff.mp hx.1) hy')
    (isClosed_le (Complex.continuous_im.sub continuous_const) (by fun_prop)) hc

theorem Slope.edge (h : Slope D r) (hz : z ∈ frontier D) (hy : y ∈ frontier D)
    (hz' : ‖z‖ < r) (hy' : ‖y‖ < r) : |z.im-y.im| ≤ |z.re-y.re| := by
  have hi := h.difference hz hy hz' hy'
  have hj := h.difference hy hz hy' hz'
  rw [norm_sub_rev] at hj
  have he := Complex.norm_le_abs_re_add_abs_im (z-y)
  rw [Complex.sub_re,Complex.sub_im] at he
  have hh : |z.im-y.im| ≤ ‖z-y‖/3 := abs_le.mpr ⟨by linarith only [hj],hi⟩
  linarith only [hi,hj,he,hh,norm_nonneg (z-y)]

theorem circular_shoulder (h : Slope D r) (hf : Thin D r) (he : |e| = 1) (ha : 0 < a)
    (ht : t ∈ Icc 0 (10^12*a)) (hr : a ≤ r) (hb : sides t a e ⊆ ball 0 r)
    (hc : CircleOn D (sides t a e) r) : Nonempty (Shoulder D (t:ℂ) 1 a e) := by
  obtain ⟨p,R,hR,hh⟩ := hc
  have hp : 0 < R := ha.trans_le (hr.trans hR)
  have hu := sides_band (t := t) (e := e) ha
  have hl (z : ℂ) (hz : z ∈ band (t:ℂ) 1 a e) :
      ‖z‖ < 2*r ∧ ‖z‖ < 10^15*a := by
    have hi := sides_norm ht.1 he (hu hz)
    exact ⟨by linarith only [mem_ball_zero_iff.mp (hb (hu hz)),hr,ha],
      by linarith only [hi,ht.2,ha]⟩
  have low (z : ℂ) (hz : z ∈ band (t:ℂ) 1 a e) (hy : (coord (t:ℂ) 1 z).im = -(2*a)) :
      z ∈ D := by
    by_contra hn
    rw [real_im (Complex.ofReal_im _)] at hy
    linarith only [hf.low _ hn (hl z hz).1,hy,(hl z hz).2,ha]
  have high (z : ℂ) (hz : z ∈ band (t:ℂ) 1 a e) (hy : (coord (t:ℂ) 1 z).im = 2*a) :
      z ∉ D := by
    intro hn
    rw [real_im (Complex.ofReal_im _)] at hy
    linarith only [hf.high _ hn (hl z hz).1,hy,(hl z hz).2,ha]
  have at_point (A : Set ℂ) (ha' : D ∩ sides t a e = A ∩ sides t a e) :
      ∀ z ∈ sides t a e, z ∈ D ↔ z ∈ A := by
    intro z hz
    simpa only [mem_inter_iff,hz,and_true] using Set.ext_iff.mp ha' z
  have boundary (z : ℂ) (hz : z ∈ band (t:ℂ) 1 a e) (hw : dist z p = R) :
      z ∈ frontier D := by
    rcases hh with hh|hh
    · refine frontier_local (sides_open t a e) (hu hz) (fun y h => (at_point _ hh y h).symm) ?_
      rw [frontier_ball _ hp.ne']
      exact mem_sphere.mpr hw
    refine frontier_local (sides_open t a e) (hu hz) (fun y h => (at_point _ hh y h).symm) ?_
    rw [frontier_compl,frontier_closedBall _ hp.ne']
    exact mem_sphere.mpr hw
  refine ⟨p,R,hr.trans hR,?_,?_,?_⟩
  · have hg (A : Set ℂ) (hc : D ∩ sides t a e = A ∩ sides t a e) :
        D ∩ band (t:ℂ) 1 a e = A ∩ band (t:ℂ) 1 a e := by
      ext z
      exact and_congr_left fun hz => at_point _ hc z (hu hz)
    exact hh.imp (hg _) (hg _)
  · rcases hh with hh|hh
    · left
      exact ⟨fun z hz hy => (mem_ball.mp ((at_point _ hh z (hu hz)).mp (low _ hz hy))).le,
        fun z hz hy => le_of_not_gt fun ht =>
          high z hz hy ((at_point _ hh z (hu hz)).mpr (mem_ball.mpr ht))⟩
    right
    refine ⟨fun z hz hy => le_of_not_gt fun ht => high z hz (by rwa [neg_neg] at hy)
      ((at_point _ hh z (hu hz)).mpr (fun h => ht.not_ge (mem_closedBall.mp h))),?_⟩
    exact fun z hz hy => le_of_not_gt fun ht =>
      ((at_point _ hh z (hu hz)).mp (low _ hz hy)) (mem_closedBall.mpr ht.le)
  intro z hz hz' y hy hy'
  rw [real_im (Complex.ofReal_im _),real_im (Complex.ofReal_im _),real_re,real_re,
    sub_sub_sub_cancel_right]
  exact h.edge (boundary _ hz hz') (boundary _ hy hy')
    (mem_ball_zero_iff.mp (hb (hu hz))) (mem_ball_zero_iff.mp (hb (hu hy)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! Of twenty candidate scales for each readout, at least one misses
every change of supporting circle. The buffer around each candidate
shoulder survives the angular turn of the pivot. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set

variable {r t a e l : ℝ} {D A B : Set ℂ} {z : ℂ}

def clear (J : Finset ℝ) (t a : ℝ) : Prop :=
  ∀ u ∈ J, |u-t| ∉ Ioo (10*a) (20*a)

theorem choose_scale (ht : 0 < t) {J : Finset ℝ} (hJ : J.card < 20) :
    ∃ a ∈ Icc (t/10^12) (t/10^6), clear J t a := by
  classical
  let q := fun i : Fin 20 => (2:ℝ)^i.val * (t/10^12)
  have hb (i : Fin 20) : q i ∈ Icc (t/10^12) (t/10^6) := by
    have hp : 0 ≤ t/10^12 := by positivity
    have hy := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show i.val ≤ 19 from Nat.le_of_lt_succ i.isLt)
    exact ⟨le_mul_of_one_le_left hp (one_le_pow₀ (by norm_num)),
      (mul_le_mul_of_nonneg_right hy hp).trans (by linarith only [ht])⟩
  have hs (i j : Fin 20) (h : i < j) : 2*q i ≤ q j := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i.val+1 ≤ j.val from h)
    rw [pow_succ'] at hh
    unfold q
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  by_contra hn
  have hh (i : Fin 20) : ∃ z : ↥J, |z.val-t| ∈ Ioo (10*q i) (20*q i) := by
    by_contra h
    exact hn ⟨_,hb i,fun u hu hi => h ⟨⟨u,hu⟩,hi⟩⟩
  choose f hf using hh
  have hi (i j : Fin 20) (h : i < j) : f i ≠ f j := by
    intro he
    have hh := (hf i).2
    rw [he] at hh
    linarith only [hh,(hf j).1,hs i j h]
  have hk : Function.Injective f := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => hi j i h he.symm) (le_of_not_gt fun h => hi i j h he)
  have hh := Fintype.card_le_of_injective f hk
  rw [Fintype.card_fin,Fintype.card_coe] at hh
  exact hJ.not_ge hh

def margin (t a e : ℝ) :=
  {z : ℂ | e*(z.re-t) ∈ Ioo (10*a) (20*a) ∧ |z.im| < 5*a}

theorem sides_margin (ha : 0 < a) : sides t a e ⊆ margin t a e :=
  fun _ hz => ⟨⟨by linarith only [hz.1.1,ha],by linarith only [hz.1.2,ha]⟩,
    by linarith only [hz.2,ha]⟩

theorem spin_margin (hl : |l| ≤ 1/10^15) (he : |e| = 1) (ha : 0 < a)
    (ht : t ∈ Icc 0 (10^12*a)) (hz : z ∈ sides t a e) : spin (-l) z ∈ margin t a e := by
  have hs := sides_norm ht.1 he hz
  have hm : |(-l)| * ‖z‖ ≤ a := by
    rw [abs_neg]
    exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
      (by linarith only [ht.2,hs,ha])
  have hh : |e*((spin (-l) z).re-t)-e*(z.re-t)| ≤ a := by
    rw [← mul_sub,abs_mul,he,one_mul,sub_sub_sub_cancel_right]
    exact (spin_delta_re (-l) z).trans hm
  have hy := (spin_delta_im (-l) z).trans hm
  exact ⟨⟨by linarith only [hz.1.1,(abs_le.mp hh).1],
    by linarith only [hz.1.2,(abs_le.mp hh).2]⟩,abs_lt.mpr
    ⟨by linarith only [(abs_lt.mp hz.2).1,(abs_le.mp hy).1],
      by linarith only [(abs_lt.mp hz.2).2,(abs_le.mp hy).2]⟩⟩

theorem CircleOn.swing (h : CircleOn D B r) (hf : ∀ z ∈ A, spin (-l) z ∈ B) :
    CircleOn (Pivot.swing D l) A r := by
  obtain ⟨o,R,hR,hh⟩ := h
  have hd (z : ℂ) : dist z (spin l o) = dist (spin (-l) z) o := by
    rw [dist_eq_norm,dist_eq_norm,← spin_norm (-l) (z-spin l o)]
    have hi : spin (-l) (z-spin l o) = spin (-l) z - o := by
      rw [show spin (-l) (z-spin l o) = spin (-l) z-spin (-l) (spin l o) by
        simp only [spin,mul_sub],spin_undo]
    rw [hi]
  refine ⟨spin l o,R,hR,?_⟩
  rcases hh with hh|hh
  · left
    ext z
    rw [mem_inter_iff,mem_inter_iff]
    refine and_congr_left fun hz => ?_
    simpa only [Pivot.swing,mem_preimage,mem_inter_iff,hf z hz,and_true,mem_ball,hd z] using
      Set.ext_iff.mp hh (spin (-l) z)
  right
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  refine and_congr_left fun hz => ?_
  simpa only [Pivot.swing,mem_preimage,mem_inter_iff,hf z hz,and_true,mem_compl_iff,
    mem_closedBall,hd z] using Set.ext_iff.mp hh (spin (-l) z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
