module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window.Product

/-! A single choice of the auxiliary displacement and window radius
works for every inner exit radius up to one quarter of the mark
separation. The constants are fixed before choosing the free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge Bridge.Prediction
open NonGaussian.Threshold (axial axial_pos axial_antitone betaChi_pos free_at_chi twoPoint_nonneg)
open NonGaussian.Qualification (amplitude amplitude_pos)
open StatisticalMechanics.PhaseDiagram Scaling.Record
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N j s K r : ℕ} {x y : Cell N} {L t S C F D p A : ℝ}

structure Charges (x y : Cell N) (L t S : ℝ) (r j : ℕ) (C : ℝ) : Prop where
  single : ∀ a ∈ band (N := N) x.val t S, ∀ u v : Cell N,
    2*S ≤ dist u.val x.val → 2*S ≤ dist v.val x.val →
      forward (G N) (ball x.val L) x y (a,a) (u,v) ≤
        ENNReal.ofReal (C * amplitude ν (2^j)^3 * (axial ν r + twoPoint ν (u.val-v.val)))
  paired : ∀ a ∈ band (N := N) x.val t S, ∀ c ∈ band (N := N) x.val t S,
    t ≤ dist a.val c.val → forward (G N) (ball x.val L) x y (a,a) (c,c) ≤
      ENNReal.ofReal (C * amplitude ν (2^j)^4)

theorem Ready.charges (h : Ready x y L t S s r K C) (hC : 0 < C) (hD : 0 < D)
    (hb : amplitude ν (r/4) ≤ D * amplitude ν (2^j))
    (hf : axial ν r ≤ F * axial ν s) :
    Charges x y L t S r j (max (24*C*D^3*F) (96*C*D^4*F^2)) := by
  have hs := axial_pos free_at_chi s
  have hr := axial_pos free_at_chi r
  have ha := amplitude_pos free_at_chi (r/4)
  have hj := amplitude_pos free_at_chi (2^j)
  have ht := (div_le_iff₀ hs).mpr hf
  constructor
  · intro a h₁ u v hu hv
    refine (h.single h₁ hu hv).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg hr.le (twoPoint_nonneg free_at_chi _))))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hb 3) (by positivity))
      ht (by positivity) (by positivity)).trans_eq (by ring)
  intro a h₁ c h₂ hac
  refine (h.paired h₁ h₂ hac).trans (ENNReal.ofReal_le_ofReal
    (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hb 4) (by positivity))
    (pow_le_pow_left₀ (by positivity) ht 2) (by positivity) (by positivity)).trans_eq (by ring)

theorem local_charges (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hw : ∃ C > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ C * volumeWeight ν j)
    (V : Contact.Annulus) (l : ℕ) :
    ∃ d : ℕ, ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ x y : Cell N, x.val ∈ Contact.region V j → ∀ L S : ℝ,
      L ≤ (2:ℝ)^(j-l)/4 → (2:ℝ)^(j-l) ≤ S → S ≤ (2:ℝ)^j → dist y.val x.val ≤ L →
        Charges x y L (2^(j-l)) S (2^(j-d)) j C := by
  obtain ⟨K,hK⟩ := Prediction.shrink free_at_chi
  obtain ⟨k,_,C,hC,hprice⟩ := Window.uniform
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (4*K) (show (1:ℕ) < 2 by decide)
  obtain ⟨f,hf⟩ := pow_unbounded_of_one_lt (k+2) (show (1:ℕ) < 2 by decide)
  let d := l+e+f
  obtain ⟨D,hD,hb⟩ := previous hw d
  obtain ⟨F,hF,hu⟩ := Window.past hp hA hg d
  have hpC := zero_lt_one.trans_le hC
  have hpF := zero_lt_one.trans_le hF
  refine ⟨d,max (24*C*D^3*F) (96*C*D^4*F^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (d+2)] with j hj
  let s : ℕ := 2^(j-(l+e))
  have hj' : l+e+f+2 ≤ j := hj
  have hgap : ((K*s : ℕ):ℝ) ≤ (2:ℝ)^(j-l)/4 := by
    rw [le_div_iff₀' (by norm_num)]
    have ht := contract he.le (show l+e ≤ j by omega)
    rw [Nat.mul_assoc] at ht
    exact_mod_cast ht
  have hratio : axial ν (2^(j-d)) ≤ F * axial ν s :=
    (hu j (by omega)).trans (mul_le_mul_of_nonneg_left
      (axial_antitone free_at_chi (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))) hpF.le)
  filter_upwards [room V j (K*s)] with N hN x y hx L S hl ht hS hy
  refine Ready.charges (s := s) (K := K) ?_ hpC hD (hb j hj) hratio
  refine ⟨hK,by unfold s; positivity,hgap,⟨remote hK hgap,hl,ht,hy⟩,?_,
    hprice (by positivity) (contract hf.le (show l+e+f ≤ j by omega))⟩
  intro a ha
  exact hN x.val hx a.val ((Finset.mem_filter.mp ha).2.2.le.trans hS)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
