module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Crowd
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Linear

/-! Transfer the separation of a weighted tuple to the actual law
of a bridge starting at arbitrary residual radii. The close marks
are paid by a continuous reading of the full clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Bridge.Chain (see integrable_end)
open Bridge.Chain.Adaptive (lapse lapse_product_nonneg)
open Long.Cone.Calm (integrable_lapse_prod)
open scoped Classical

variable {I E : Type}

structure Local (q : I → ℝ) (D : Finset Site) (P : Site → I) (R : ℕ)
    (H : (I → ℝ) → ℝ) : Prop where
  smooth : Continuous H
  nonneg : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ H r
  cover : ∀ r, 0 ≤ r → r ≤ q → ∀ n ≤ R, ∀ x, visits
    (fun i : ↥D => q (P i.val) - r (P i.val)) Subtype.val n x ≤ H r

variable {q p r : I → ℝ} {D : Finset Site} {P : Site → I}
  {H : (I → ℝ) → ℝ} {R B l m : ℕ} {d : Site → ℝ} {ε : ℝ}

theorem Local.residual (h : Local q D P R H) (hp : p ≤ q) (hr : 0 ≤ r) (hr' : r ≤ p)
    (hd : ∀ i ∈ D, 0 ≤ d i ∧ d i ≤ 1) (n : ℕ) (hn : n ≤ R) (x : Site) :
    visits (fun i : ↥D => d i.val * (p (P i.val) - r (P i.val))) Subtype.val n x ≤ H r := by
  refine le_trans ?_ (h.cover r hr (hr'.trans hp) n hn x)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by split <;> norm_num)
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (hr' _)) (hd i.val i.property).2).trans
    (sub_le_sub (hp _) le_rfl)

def marks (P : Site → I) (p : I → ℝ) (d : Site → ℝ)
    (w : Fin m → ↥D) (h : Bridge.History I) : ℝ :=
  product (d ∘ Subtype.val) w *
    ((List.ofFn fun i => P (w i).val).map fun x => lapse p x h).prod

theorem mark_read (w : Fin m → ↥D) (h : Bridge.History I) (hh : h 0 ≤ p) :
    marks P p d w h =
      product (fun i : ↥D => d i.val * (p (P i.val) - h 0 (P i.val))) w := by
  simp only [marks,List.map_ofFn,List.prod_ofFn,product,Function.comp_apply,lapse,
    max_eq_right (sub_nonneg.mpr (hh _)),Finset.prod_mul_distrib]

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E) (a b : I)

def spaced (D : Finset Site) (P : Site → I) (p : I → ℝ) (d : Site → ℝ)
    (t : Site) (m B l : ℕ) :=
  ∑ w ∈ spread m (Subtype.val : ↥D → Site) t B l,
    ∫ h, marks P p d w h ∂Bridge.Marked.law G p a b

theorem spaced_eq (P : Site → I) (d : Site → ℝ) (t : Site) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    spaced G a b D P p d t m B l =
      ∫ h, ∑ w ∈ spread m (Subtype.val : ↥D → Site) t B l,
        marks P p d w h ∂Bridge.Marked.law G p a b := by
  exact (integral_finsetSum _ fun w _ =>
    (integrable_lapse_prod G hp hp' a b _).const_mul _).symm

theorem clock_bound (t : Site) (h : Local q D P (B*l+2*l) H)
    (hp : 0 ≤ p) (hp' : p ≤ q) (hq : q ≤ 1)
    (hd : ∀ i ∈ D, 0 ≤ d i ∧ d i ≤ 1)
    (hB : 1 ≤ B) (hl : 1 ≤ l) (hε : 0 < ε) (m : ℕ) :
    (∑ i ∈ D, d i * see G p a b (fun r => p (P i)-r (P i))) ≤
      ε * Bridge.response G p a b + ((m:ℝ)+2)^2 * see G p a b H +
      (ε^(m+1))⁻¹ * spaced G a b D P p d t (m+2) B l := by
  have := Bridge.Marked.law_finite G a b hp
  let Q := Bridge.Marked.law G p a b
  let A := spread (m+2) (Subtype.val : ↥D → Site) t B l
  let F (r : I → ℝ) := ∑ i ∈ D, d i * (p (P i)-r (P i))
  have hf : Continuous F := continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_const.sub (continuous_apply _))
  have ht : Integrable (fun s => ∑ w ∈ A, marks P p d w s) Q :=
    integrable_finsetSum _ fun w _ =>
      (integrable_lapse_prod G hp (hp'.trans hq) a b _).const_mul _
  have he : (∑ i ∈ D, d i * see G p a b (fun r => p (P i)-r (P i))) = see G p a b F := by
    unfold F
    rw [Bridge.Chain.see_sum G hp a b D (f := fun i r => d i * (p (P i) - r (P i)))
      (fun _ => continuous_const.mul (continuous_const.sub (continuous_apply _)))]
    exact Finset.sum_congr rfl fun i _ => (Bridge.Chain.see_mul G _ _ _ _ _).symm
  let M (s : Bridge.History I) := ∑ w ∈ A, marks P p d w s
  have hi : Integrable (fun s => ε + ((m:ℝ)+2)^2 * H (s 0)) Q :=
    (integrable_const (μ := Q) ε).add ((integrable_end G hp a b h.smooth).const_mul _)
  have hv : Integrable (fun s => (ε^(m+1))⁻¹ * M s) Q := ht.const_mul _
  have hu : (∫ s, F (s 0) ∂Q) ≤ ∫ s, ε + ((m:ℝ)+2)^2 * H (s 0) +
      (ε^(m+1))⁻¹ * M s ∂Q := by
    refine integral_mono_ae (integrable_end G hp a b hf)
      (hi.add (ht.const_mul _)) ?_
    filter_upwards [Bridge.Marked.law_bound G a b hp] with s hs
    have hn : 0 ≤ (fun i : ↥D => d i.val * (p (P i.val) - s 0 (P i.val))) :=
      fun i => mul_nonneg (hd _ i.property).1 (sub_nonneg.mpr (hs.2 _))
    have hh := linear Subtype.val t hn hB hl (h.residual hp' hs.1 hs.2 hd)
      (h.nonneg _ hs.1 (hs.2.trans hp')) hε m
    unfold F M A
    simp only [mark_read _ _ hs.2]
    rw [Finset.sum_subtype D (fun _ => Iff.rfl) (fun i => d i * (p (P i)-s 0 (P i)))]
    exact hh
  rw [integral_add hi hv,integral_add (integrable_const ε)
    ((integrable_end G hp a b h.smooth).const_mul _),
    integral_const,smul_eq_mul,integral_const_mul,integral_const_mul] at hu
  rw [he,spaced_eq G a b P d t hp (hp'.trans hq),mul_comm ε]
  unfold Q at hu
  rw [Bridge.Marked.law_real G a b hp] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
