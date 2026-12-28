module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Terminal

/-! The terminal contraction follows from the two actual magnetic
stencils and one derivative test along a radial segment. No endpoint
constant, denominator estimate or pathwise normalization is assigned
by the test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Critical Heat Filter NonGaussian Set
open Reheat (profile)
open scoped Topology

variable {N m M : ℕ} {s d K Δ e C B κ r a L : ℝ} {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {t : ℝ} {P Q : FieldLaw 2} {x : Table N s}
    {i : Fin (2*x.n)}

theorem contraction (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hd : Bond.Detected Q Δ e) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (ht : 0 < t) (hC : 0 ≤ C) (hc : PairCost P Δ C) (hΔ : 0 < Δ) (hκ : 0 ≤ κ)
    (hz : Tendsto (fun j => rate betaChi (Unit.T ν) Thermal.m (u j) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hs : Far N s) (hD : d ∈ Ioc (0:ℝ) 1)
    (hsep : ∀ j k, j ≠ k → d ≤ dist (x.x j) (x.x k)) (hx : ‖x.x i‖ ≤ N+3)
    (hr : r ∈ Ioc (0:ℝ) 1) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hpay : Payment x P Δ C K B d)
    (hres : Residual (plain x P Δ i r) (marked x P Δ i r) s m K)
    (ha : a ≤ step r m)
    (hder : Derivative (unmarkedPath x P i) (markedPath x P i) a B L (s^(-(11:ℝ))) M) :
    Nonempty (Contraction (x.value P κ) L B (s^(-(11:ℝ)))) := by
  obtain ⟨roots,hstable,hlen,hprice,h₁,h₂⟩ := hres
  obtain ⟨Z,hZ,hZ',hf₁,hf₂⟩ := Origin.common hf hν hS hp hb hd h ht hC hc hΔ hz hg
    hs x hD hsep hx (step_pos hr) (step_antitone hr.1) (step_zero r)
  let R := 2^(2*x.n) * Component.wickCost (2*x.n) C / d ^ (Δ*(2*x.n:ℕ))
  have hR : 0 ≤ R := (hpay.positive.le.trans hZ).trans hZ'
  have hu : x.plain P x.x ≤ B := (hZ.trans hZ').trans
    ((le_mul_of_one_le_left hR hK).trans hpay.price)
  have hT := hb.tendsto_T hν hp
  have hval (j : ℕ) : |plain x P Δ i r j| ≤ R := by
    have hn := Sign.nonneg hν hS hp h hT ht.le (Sign.neutral x.n)
      (Origin.injective x.factors.injective (x.x i) (step_pos hr j).1)
    have hp' : 0 ≤ plain x P Δ i r j :=
      mul_nonneg (Real.rpow_nonneg (step_pos hr j).1.le _) hn
    rw [abs_of_nonneg hp']
    exact Origin.upper hν hS hp h hT ht.le hC hc (Sign.neutral x.n) hsep hD
      (x.x i) (step_pos hr j)
  refine ⟨{
    roots := roots
    stable := hstable
    q := 1/2
    ratio := by norm_num
    H := s^(-(11:ℝ))/4
    error := le_of_eq (by ring)
    Z := Z
    x := plain x P Δ i r
    y := marked x P Δ i r
    first := hf₁
    second := hf₂
    residual := h₁
    markedResidual := h₂
    U := fun j => unmarkedPath x P i ∘ route (step r j.val)
    A := fun j => markedPath x P i ∘ route (step r j.val)
    scale := fun j => (step r j.val) ^ (Δ*(2*x.n:ℕ))
    unmarked := fun j => by rw [Function.comp_apply,route_one]; rfl
    marked := fun j => by rw [Function.comp_apply,route_one]; rfl
    size := ⟨R,hR,fun j _ => hval j,
      (mul_le_mul_of_nonneg_right hprice hR).trans hpay.price⟩
    lower := hpay.linear.trans
      (mul_le_mul_of_nonneg_left (hZ.trans (le_abs_self _)) hB)
    initial := (x.marked P x.x - x.plain P x.x) / x.plain P x.x
    start := fun j => by rw [Function.comp_apply,Function.comp_apply,route_zero,
      (base x i P).1,(base x i P).2]
    weight := (hpay.initial hκ hu).trans (le_add_of_nonneg_right (Real.rpow_nonneg hs.positive.le _))
    bound := ?_
    order := M
    derivative := ?_ }⟩
  · intro j v hv
    have he := step_pos hr j.val
    have hv' := route_mem he.2 le_rfl hv
    exact hpay.motion hB hf hν hS hp hb hd h ht hΔ.le i ⟨he.1.trans_le hv'.1,hv'.2⟩
  intro j
  have hj := (Nat.le_of_lt_succ j.isLt).trans hlen
  exact hder.along (step_pos hr j.val) (ha.trans (step_antitone hr.1 hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
