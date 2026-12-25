module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Volume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic

/-! The cumulant of four charged windows is a multiple of the deficit form in
two pairs of variables, traceaxis/exchange.md, 正交亏损的符号. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric spinSymmetric_of_isotropic)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Fourth (green cross form)
open Growth (labels table table_neutral charge_one)
open Growth.Chain (table_eq continuous_labels)
open Tensor (cumulant)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {S : Finset Site} {f g h k : Site → ℝ}

/-- A finite window with prescribed values. -/
def window (S : Finset Site) (f : Site → ℝ) : Site →₀ ℝ := ∑ x ∈ S, Finsupp.single x (f x)

theorem window_apply (S : Finset Site) (f : Site → ℝ) (x : Site) :
    window S f x = if x ∈ S then f x else 0 := by
  classical
  simp [window, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem field_window (i : Fin N) (S : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) :
    Fourth.field i (window S f) σ = ∑ x ∈ S, f x * (σ x).val i := by
  rw [Fourth.field_eq, window, map_sum]
  simp

/-- The charged field of a window. -/
def charged (i j : Fin N) (S : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) : ℂ :=
  ∑ x ∈ S, (f x : ℂ) * coord i j (σ x)

theorem charged_eq (i j : Fin N) (S : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) :
    charged i j S f σ = (Fourth.field i (window S f) σ : ℂ) + Complex.I * Fourth.field j (window S f) σ := by
  rw [charged, field_window, field_window]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coord]
  ring

theorem conj_charged (i j : Fin N) (S : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) :
    conj (charged i j S f σ) = ∑ x ∈ S, (f x : ℂ) * conj (coord i j (σ x)) := by
  simp [charged]

private theorem sum_table (P M : Site → Site → Site → Site → Multiset Site) :
    ∑ u ∈ S, ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, f u * g v * h x * k y *
        table i j ν (P u v x y) (M u v x y) =
      ∫ σ, (∑ u ∈ S, ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, ((f u * g v * h x * k y : ℝ) : ℂ) *
        labels i j (P u v x y) (M u v x y) σ).re ∂ν.toMeasure := by
  have hi (r : ℝ) (P M : Multiset Site) :
      Integrable (fun σ => r * (labels i j P M σ).re) ν.toMeasure :=
    Fourth.integrable ((Complex.continuous_re.comp (continuous_labels i j P M)).const_mul r)
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi _ _ _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun v _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi _ _ _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi _ _ _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi _ _ _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, table_eq]

private theorem sum_pair (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (ho : IsIsotropic ν) (f g : Site → ℝ) :
    ∑ u ∈ S, ∑ x ∈ S, f u * g x * charge i j 1 ν (x-u) =
      2 * green i ν (window S f) (window S g) := by
  have hc (z : Site) : Continuous fun σ : SpinConfiguration N => (σ z).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_spin N z)
  have hi (u x : Site) : Integrable (fun σ : SpinConfiguration N =>
      f u * (σ u).val i * (g x * (σ x).val i)) ν.toMeasure :=
    Fourth.integrable (((hc u).const_mul _).mul ((hc x).const_mul _))
  simp only [green, field_window, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun x _ => hi u x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun x _ => hi u x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (σ : SpinConfiguration N) : f u * (σ u).val i * (g x * (σ x).val i) =
      f u * g x * ((σ u).val i * (σ x).val i) := by ring
  simp only [he]
  rw [integral_const_mul, hs.coordinate_pair ht, charge_one ht ho]
  ring

theorem integral_four {a b c d : SpinConfiguration N → ℝ} (ha : Integrable a ν.toMeasure)
    (hb : Integrable b ν.toMeasure) (hc : Integrable c ν.toMeasure)
    (hd : Integrable d ν.toMeasure) :
    (∫ σ, a σ + b σ + c σ + d σ ∂ν.toMeasure) = (∫ σ, a σ ∂ν.toMeasure) + (∫ σ, b σ ∂ν.toMeasure) +
      (∫ σ, c σ ∂ν.toMeasure) + ∫ σ, d σ ∂ν.toMeasure := by
  have h1 := integral_add ha hb
  have h2 := integral_add (ha.add hb) hc
  have h3 := integral_add ((ha.add hb).add hc) hd
  simp only [Pi.add_apply] at h1 h2 h3
  rw [h3, h2, h1]

/-- Four windows with the signs `+,+,-,-`. -/
theorem cumulant_sum (hij : i ≠ j) (ht : IsTranslationInvariant ν) (ho : IsIsotropic ν)
    (S : Finset Site) (f g h k : Site → ℝ) :
    ∑ u ∈ S, ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, f u * g v * h x * k y * cumulant i j ν u v x y =
      -8 * form i j ν (window S f) (window S g) (window S h) (window S k) := by
  have hs := spinSymmetric_of_isotropic ho
  let X (a : Site → ℝ) := Fourth.field i (window S a)
  let Y (a : Site → ℝ) := Fourth.field j (window S a)
  have hX (a : Site → ℝ) : Continuous (X a) := Fourth.continuous_field i _
  have hY (a : Site → ℝ) : Continuous (Y a) := Fourth.continuous_field j _
  let M (a b c d : Site → ℝ) : ℝ := ∫ σ, X a σ * X b σ * (Y c σ * Y d σ) ∂ν.toMeasure
  have hM (a b c d : Site → ℝ) :
      Integrable (fun σ => X a σ * X b σ * (Y c σ * Y d σ)) ν.toMeasure :=
    Fourth.integrable (((hX a).mul (hX b)).mul ((hY c).mul (hY d)))
  have hMp (a b c d : Site → ℝ) : M a b c d = M c d a b := by
    have := Fourth.cross_pair (i := i) (j := j) hs (window S a) (window S b) (window S c) (window S d)
    simp only [cross] at this
    simp only [M, X, Y]
    linarith
  have h1 : ∑ u ∈ S, ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, f u * g v * h x * k y * table i j ν {u,v} {x,y} =
      ∫ σ, (charged i j S f σ * (charged i j S g σ * (conj (charged i j S h σ) *
        conj (charged i j S k σ)))).re ∂ν.toMeasure := by
    rw [sum_table (fun u v _ _ => {u,v}) fun _ _ x y => {x,y}]
    refine integral_congr_ae (.of_forall fun σ => congrArg Complex.re ?_)
    rw [conj_charged, conj_charged, charged, charged]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [labels, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    push_cast
    ring
  have h2 : 0 = ∫ σ, (charged i j S f σ * (charged i j S g σ * (charged i j S h σ *
        charged i j S k σ))).re ∂ν.toMeasure := by
    have h0 := sum_table (S := S) (f := f) (g := g) (h := h) (k := k) (i := i) (j := j) (ν := ν)
      (fun u v x y => {u,v,x,y}) fun _ _ _ _ => 0
    have hz (u v x y : Site) : table i j ν {u,v,x,y} 0 = 0 := table_neutral ho hij (by simp)
    simp only [hz, mul_zero, Finset.sum_const_zero] at h0
    rw [h0]
    refine integral_congr_ae (.of_forall fun σ => congrArg Complex.re ?_)
    rw [charged, charged, charged, charged]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [labels, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_zero, Multiset.prod_zero]
    push_cast
    ring
  have hcc (a : Site → ℝ) : Continuous (charged i j S a) := by
    have : charged i j S a = fun σ => (X a σ : ℂ) + Complex.I * Y a σ :=
      funext fun σ => charged_eq i j S a σ
    rw [this]
    exact (Complex.continuous_ofReal.comp (hX a)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hY a)))
  have h3 : ∑ u ∈ S, ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, f u * g v * h x * k y * table i j ν {u,v} {x,y} =
      4 * (M f h g k + M f k g h) := by
    have hI : Integrable (fun σ => (charged i j S f σ * (charged i j S g σ *
        (conj (charged i j S h σ) * conj (charged i j S k σ)))).re) ν.toMeasure :=
      Fourth.integrable (Complex.continuous_re.comp ((hcc f).mul ((hcc g).mul
        ((Complex.continuous_conj.comp (hcc h)).mul (Complex.continuous_conj.comp (hcc k))))))
    have hJ : Integrable (fun σ => (charged i j S f σ * (charged i j S g σ *
        (charged i j S h σ * charged i j S k σ))).re) ν.toMeasure :=
      Fourth.integrable (Complex.continuous_re.comp ((hcc f).mul ((hcc g).mul
        ((hcc h).mul (hcc k)))))
    rw [h1, ← sub_zero (∫ σ, _ ∂_), h2, ← integral_sub hI hJ]
    have he (σ : SpinConfiguration N) :
        (charged i j S f σ * (charged i j S g σ * (conj (charged i j S h σ) *
          conj (charged i j S k σ)))).re - (charged i j S f σ * (charged i j S g σ *
            (charged i j S h σ * charged i j S k σ))).re =
        2 * (X f σ * X h σ * (Y g σ * Y k σ)) + 2 * (X f σ * X k σ * (Y g σ * Y h σ)) +
          2 * (X g σ * X h σ * (Y f σ * Y k σ)) + 2 * (X g σ * X k σ * (Y f σ * Y h σ)) := by
      simp only [charged_eq, X, Y]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
        Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simp only [he]
    have hsum : 4 * (M f h g k + M f k g h) =
        2 * M f h g k + 2 * M f k g h + 2 * M g h f k + 2 * M g k f h := by
      rw [hMp g h f k, hMp g k f h]
      ring
    have h2M (a b c d : Site → ℝ) := (hM a b c d).const_mul 2
    rw [hsum]
    simp only [M, ← integral_const_mul]
    exact integral_four (h2M f h g k) (h2M f k g h) (h2M g h f k) (h2M g k f h)
  have h4 (a b c d : Site → ℝ) : (∑ u ∈ S, ∑ x ∈ S, a u * c x * charge i j 1 ν (x-u)) *
      (∑ v ∈ S, ∑ y ∈ S, b v * d y * charge i j 1 ν (y-v)) =
      4 * (green i ν (window S a) (window S c) * green i ν (window S b) (window S d)) := by
    rw [sum_pair hs ht ho, sum_pair hs ht ho]
    ring
  have h5 : ∑ u ∈ S, ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, f u * g v * h x * k y *
      (charge i j 1 ν (x-u) * charge i j 1 ν (y-v)) =
      4 * (green i ν (window S f) (window S h) * green i ν (window S g) (window S k)) := by
    rw [← h4, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h6 : ∑ u ∈ S, ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, f u * g v * h x * k y *
      (charge i j 1 ν (y-u) * charge i j 1 ν (x-v)) =
      4 * (green i ν (window S f) (window S k) * green i ν (window S g) (window S h)) := by
    rw [← h4, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [cumulant, mul_sub, Finset.sum_sub_distrib]
  rw [h3, h5, h6]
  simp only [form, cross]
  change _ = -8 * ((_ - M f h g k + (_ - M f k g h)) / 2)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
