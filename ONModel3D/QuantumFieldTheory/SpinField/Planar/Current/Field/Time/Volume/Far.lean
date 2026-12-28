module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Convert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Tuple

/-! Charging a separated sample to one leg and at most one
visit. Every retained endpoint is paid at a fixed site before
integrating over the stopping rule. Thus the payments use the
initial ordinary graph and not the law of the selected sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Bridge.Chain.Adaptive (weakPrice weakPrice_ofFn padUnit tupleCost)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain Comparable state Priced Paired GoodPads)
open Relative.Probe (frame)
open NonGaussian.Threshold (axial)
open scoped Classical

variable {α : Type} [Fintype α] {n V : ℝ}

def fee (m : ℕ) (V n H T W : ℝ) :=
  ((m:ℝ)+2) * n^(m+1) * (8 * H) +
    V⁻¹ * (((m:ℝ)+2) * n^(m+1) * (512 * T) +
      ((m:ℝ)+2)*((m:ℝ)+1)*n^m * (512 * W))

theorem fee_sum {d f F : α → ℝ} {g G : α → α → ℝ}
    (hd : ∀ x, 0 ≤ d x ∧ d x ≤ 1) (hn : ∑ x, d x ≤ n) (hV : 0 ≤ V)
    (hf : 0 ≤ f) (hg : ∀ x y, 0 ≤ g x y) (hF : 0 ≤ F) (hG : ∀ x y, 0 ≤ G x y)
    (hp : ∀ x, 0 < d x → f x ≤ 8 * F x)
    (hq : ∀ x y, 0 < d x → 0 < d y → g x y ≤ 512 * G x y) (m : ℕ) :
    ∑ w : Fin (m+2) → α, product d w *
      ((∑ i, f (w i)) + V⁻¹ * ∑ i, ∑ j, g (w i) (w j)) ≤
      fee m V n (∑ x, F x) (∑ x, G x x) (∑ x, ∑ y, G x y) := by
  have hd₀ : 0 ≤ ∑ x, d x := Finset.sum_nonneg fun x _ => (hd x).1
  have h₁ : ∑ x, d x * f x ≤ 8 * ∑ x, F x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (hd x).1.eq_or_lt with hx|hx
    · rw [← hx,zero_mul]; exact mul_nonneg (by norm_num) (hF x)
    exact (mul_le_of_le_one_left (hf x) (hd x).2).trans (hp x hx)
  have h₂ : ∑ x, d x * g x x ≤ 512 * ∑ x, G x x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (hd x).1.eq_or_lt with hx|hx
    · rw [← hx,zero_mul]; exact mul_nonneg (by norm_num) (hG _ _)
    exact (mul_le_of_le_one_left (hg _ _) (hd x).2).trans (hq x x hx hx)
  have h₃ : ∑ x, d x * ∑ y, d y * g x y ≤ 512 * ∑ x, ∑ y, G x y := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rcases (hd x).1.eq_or_lt with hx|hx
    · rw [← hx,zero_mul]; exact mul_nonneg (by norm_num) (hG _ _)
    rcases (hd y).1.eq_or_lt with hy|hy
    · rw [← hy,zero_mul,mul_zero]; exact mul_nonneg (by norm_num) (hG _ _)
    exact (mul_le_of_le_one_left (mul_nonneg hy.le (hg _ _)) (hd x).2).trans
      ((mul_le_of_le_one_left (hg _ _) (hd y).2).trans (hq x y hx hy))
  have hn' := hd₀.trans hn
  have h₁' : 0 ≤ ∑ x, d x * f x := Finset.sum_nonneg fun x _ => mul_nonneg (hd x).1 (hf x)
  have h₂' : 0 ≤ ∑ x, d x * g x x := Finset.sum_nonneg fun x _ => mul_nonneg (hd x).1 (hg _ _)
  have h₃' : 0 ≤ ∑ x, d x * ∑ y, d y * g x y :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hd x).1
      (Finset.sum_nonneg fun y _ => mul_nonneg (hd y).1 (hg _ _))
  rw [price_sum,fee]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hn _) (by positivity))
      h₁ h₁' (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hn _) (by positivity))
        h₂ h₂' (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hn _) (by positivity))
        h₃ h₃' (by positivity))) (by positivity))

variable {S : Arrival} {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
  {v j B l m : ℕ} {D : Finset Site} {p : S.I → ℝ} {f : Site → Site} {d : Site → ℝ}

structure Pads (ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (v j : ℕ) (D : Finset Site) (p : S.I → ℝ) (d : Site → ℝ) (f : Site → Site) : Prop where
  good : ∀ x ∈ D, 0 < d x → f x ∈ frame S.o v ∧ ‖f x-x‖ = (2:ℝ)^j ∧
    axial ν (2^j) / 4 ≤ Bridge.response S.graph p (S.P x) (S.P (f x))

theorem Pads.lower (hh : Pads ν S v j D p d f)
    (hi : Indexed S) (hf : frame S.o v ⊆ domain S) (hc : Comparable ν S v)
    (hD : D ⊆ frame S.o v) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≤ S.q) (hq : S.q ≤ 1)
    {x : Site} (hx : x ∈ D) (hd : 0 < d x) :
    1/8 ≤ Real.sqrt (p (S.P x)) ∧ 1/8 ≤ Real.sqrt (p (S.P (f x))) := by
  have hu := hi.right (hf (hD hx))
  have he : GoodPads ν S v p {S.P x} f j := by
    intro z hz
    rw [Finset.mem_singleton.mp hz,hu]
    exact hh.good x hx hd
  have h₀ := he.radius hν hi hf hc hp hq (Finset.mem_singleton_self _)
    (Arrival.mem_panel.mpr (hu.symm ▸ hD hx))
  rwa [hu] at h₀

def price (S : Arrival) (D : Finset Site) (p : S.I → ℝ) (d : Site → ℝ)
    (f : Site → Site) (a : S.I) (V : ℝ) (w : Fin m → ↥D) :=
  product (d ∘ Subtype.val) w *
    weakPrice (Twist.Row.Retain.Calm.state S p) f (List.ofFn fun i => (w i).val)
      (S.loc a) (Real.sqrt (p a)) V

def fare (S : Arrival) (D : Finset Site) (p : S.I → ℝ)
    (f : Site → Site) (a : S.I) (m : ℕ) (V n : ℝ) :=
  fee m V n (∑ x ∈ D, Bridge.response S.graph p a (S.P x))
    (∑ x ∈ D, Bridge.pairResponse S.graph p a (S.P (f x)) (S.P x))
    (∑ x ∈ D, ∑ y ∈ D, Bridge.pairResponse S.graph p a (S.P (f y)) (S.P x))

theorem Pads.fare (hh : Pads ν S v j D p d f)
    (hi : Indexed S) (hf : frame S.o v ⊆ domain S) (hc : Comparable ν S v)
    (hD : D ⊆ frame S.o v) (hν : IsFreeBoundaryState betaChi ν)
    (hp₀ : 0 ≤ p) (hp : p ≤ S.q) (hq : S.q ≤ 1)
    (hd : ∀ x ∈ D, 0 ≤ d x ∧ d x ≤ 1) (hn : ∑ x ∈ D, d x ≤ n)
    (hV : 0 ≤ V) (a : S.I) (m : ℕ) :
    ∑ w : Fin (m+2) → ↥D, price S D p d f a V w ≤
      Volume.fare S D p f a m V n := by
  let J := Twist.Row.Retain.Calm.state S p
  let s := Real.sqrt (p a)
  let F (x : ↥D) := Bridge.response S.graph p a (S.P x.val)
  let W (x y : ↥D) := Bridge.pairResponse S.graph p a (S.P (f y.val)) (S.P x.val)
  have h₁ : ∑ x : ↥D, d x.val ≤ n := by
    rwa [← Finset.sum_subtype D (fun _ => Iff.rfl) d]
  have h₂ (x : ↥D) (hx : 0 < d x.val) : s * J.pair x.val (S.loc a) ≤ 8 * F x := by
    have h := Twist.Row.Retain.Calm.pair_response_le hi (u := a)
      (hh.lower hi hf hc hD hν hp hq x.property hx).1
    rw [hi.right (hf (hD x.property))] at h
    exact h
  have h₃ (x y : ↥D) (hx : 0 < d x.val) (hy : 0 < d y.val) :
      s * J.visit x.val (S.loc a) (f y.val) ≤ 512 * W x y := by
    have h := Twist.Row.Retain.Calm.visit_response_le hi (u := a)
      (hh.lower hi hf hc hD hν hp hq y.property hy).2
      (hh.lower hi hf hc hD hν hp hq x.property hx).1 hp₀
    rw [hi.right (hf (hD x.property)),hi.right (hf (hh.good _ y.property hy).1)] at h
    exact h
  have hs := Real.sqrt_nonneg (p a)
  have he := fee_sum (d := d ∘ Subtype.val) (f := fun x => s * J.pair x.val (S.loc a))
    (g := fun x y => s * J.visit x.val (S.loc a) (f y.val)) (F := F) (G := W)
    (fun x => hd x.val x.property) h₁ hV (fun _ => mul_nonneg hs (J.nonneg _))
    (fun _ _ => mul_nonneg hs (J.nonneg _)) (fun _ => Bridge.response_nonneg ..)
    (fun _ _ => Bridge.pairResponse_nonneg _ hp₀ _ _ _) h₂ h₃ m
  simp only [price,weakPrice_ofFn]
  refine he.trans_eq ?_
  unfold Volume.fare F W
  simp_rw [Finset.sum_subtype D (fun _ => Iff.rfl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
