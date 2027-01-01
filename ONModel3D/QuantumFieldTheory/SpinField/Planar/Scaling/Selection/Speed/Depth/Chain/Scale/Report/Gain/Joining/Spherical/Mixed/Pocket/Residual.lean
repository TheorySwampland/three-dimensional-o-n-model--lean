module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Fore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Collect the ordinary Euclidean table estimates and the finite
matrix bounds. For a native reading only labels strictly in the
domain of the common chart are tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {M P δ : ℝ} {u : Sphere} {n k : ℕ} {v : Family}
open Network.Volume (unitVolume)

structure Cost (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (F : Frame κ) (χ : J →+ E) (w : Atlas.Space) (K C H M a P δ : ℝ) : Prop where
  fit : Fit F
  ends : F.ends = b.ends
  rate : Rate χ C a
  norm : ‖w‖ = 1
  width : Width F b.unit K
  enough : F.period ≤ K
  high : 1 ≤ H
  desk : Desk b D χ (H*C) M
  pos : 0 ≤ P
  exponent : 0 ≤ δ
  legs : ∀ z : Atlas.Space, ‖z‖ = 1 →
    ∃ m, Changes (induced L z w) (snap F 1) m ∧ ∀ x, ‖χ (m x)‖ ≤ H
  labels : ∀ z : Atlas.Space, ‖z‖ = 1 →
    ∃ m, Changes (induced L z w) (snap F 16) m ∧ ∀ x, ‖χ (m x)‖ ≤ H
  exterior : Estimate b L D F χ C a P δ (fun _ => True)
  interior : ∀ z : Atlas.Space, ‖z‖ = 1 →
    Estimate b (induced L z w) D F χ C a P δ (Available F z w)

theorem Cost.width_pos (c : Cost b L D F χ w K C H M a P δ) : 0 < K :=
  F.period_pos.trans_le c.enough

theorem Cost.large (c : Cost b L D F χ w K C H M a P δ) : 1 ≤ 16*K :=
  by linarith only [F.period_gt,c.enough]

def multiplier (F : Frame κ) (K M C P a δ : ℝ) :=
  M^7*C^2*P*exp (δ*waste (4*(16*K)*F.period))/a

def enough (F : Frame κ) (K M C H P a δ : ℝ) := max (H*C) (multiplier F K M C P a δ)

theorem Cost.base (c : Cost b L D F χ w K C H M a P δ) :
    C ≤ Pocket.enough F K M C H P a δ :=
  (le_mul_of_one_le_left (zero_le_one.trans c.rate.large) c.high).trans (le_max_left ..)

def charge (K δ : ℝ) := δ*inflation (16*K)

theorem Cost.nonneg (c : Cost b L D F χ w K C H M a P δ) :
    0 ≤ charge K δ := by
  have hk := c.large
  have hd := c.exponent
  unfold charge inflation
  exact mul_nonneg hd (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hk) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Combine the two scalar costs at a cut. The old part of the
charge cancels and only the parent section remains. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {M P δ : ℝ} {u : Sphere} {n k : ℕ} {v : Family}
open Network.Volume (unitVolume)

def interior (F : Frame κ) (K M C P a δ r : ℝ) (k : ℕ) (old new : ℝ) :=
  M^2*(C*a^k*(r*exp (charge K δ*old))) *
    (P*exp (δ*(inflation (16*K)*(new-old) + waste (4*(16*K)*F.period))))

theorem Cost.interior_nonneg (c : Cost b L D F χ w K C H M a P δ)
    (hr : 0 ≤ r) (k : ℕ) (old new : ℝ) :
    0 ≤ Pocket.interior F K M C P a δ r k old new := by
  have hC := zero_lt_one.trans_le c.rate.large
  have hp := c.pos
  have ha := c.rate.positive
  unfold Pocket.interior
  positivity

set_option maxHeartbeats 700000 in
theorem Cost.expense (c : Cost b L D F χ w K C H M a P δ)
    (hr : 0 ≤ r) (hk : k ≤ n) (old new : ℝ) :
    M^3*Pocket.interior F K M C P a δ r k old new * (C*a^(n-k)*M^2) ≤
      Pocket.enough F K M C H P a δ*a^(n+1)*r*exp (charge K δ*new) := by
  have ha := c.rate.positive
  have he : exp (charge K δ*old) *
        exp (δ*(inflation (16*K)*(new-old) + waste (4*(16*K)*F.period))) =
      exp (charge K δ*new) * exp (δ*waste (4*(16*K)*F.period)) := by
    rw [← Real.exp_add,← Real.exp_add]
    unfold charge
    congr 1
    ring
  suffices hh : M^3*Pocket.interior F K M C P a δ r k old new * (C*a^(n-k)*M^2) =
      multiplier F K M C P a δ*a^(n+1)*r*exp (charge K δ*new) by
    rw [hh]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_pos ha _).le) hr) (Real.exp_pos _).le
  unfold Pocket.interior multiplier
  rw [pow_succ a n]
  have hj : a^(n-k)*a^k = a^n := by rw [← pow_add,Nat.sub_add_cancel hk]
  calc
    _ = M^7*C^2*P*r*(a^(n-k)*a^k) *
        (exp (charge K δ*old) *
          exp (δ*(inflation (16*K)*(new-old) + waste (4*(16*K)*F.period)))) := by ring
    _ = _ := by
      rw [he,hj]
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Use the native portal to localize each residual area estimate.
The bound is uniform in the number of enclosed charts. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {M P δ : ℝ} {u : Sphere} {n k : ℕ} {v : Family}
open Network.Volume (unitVolume)

open MeasureTheory Metric
variable {q : Sphere} {t : Atlas.Space}
local notation "R" => aperture F g i k
local notation "S" => reserveAt g d F.ratio.val i (R)

def Residue (F : Frame κ) (g : Graph) (z : Atlas.Space) (K : ℝ)
    (u : Sphere) (T : Section) (x : Item) :=
  InteriorAt F g z K u x ∧ Active g z K T x

omit [Fintype κ]

theorem cut_range (hm : Marking F g z i q n) (hu : SpanAt F q u k) (hr : radius q.1 ≤ 2) :
    (R) ≤ u.2.val ∧ u.2.val ≤ 2*F.period*(R) := by
  have hb := pow_le_pow_left₀ (Mobius.radius_nonneg _) hr 2
  have ht : 1 ≤ 2*Atlas.unit q.1 := by
    linarith only [Atlas.unit_eq q.1,mul_le_mul_of_nonneg_left hb (Atlas.unit_pos q.1).le]
  refine ⟨(hm.first k).2.trans hu.lower,hu.upper.trans ?_⟩
  rw [aperture,hm.origin]
  have hz := mul_le_mul_of_nonneg_right ht
    (mul_pos F.period_pos (mul_pos q.2.property (pow_pos F.ratio.property k))).le
  linarith only [hz]

theorem residual (h : Fit F) (hk : 1 ≤ K)
    (hz : ‖z‖ = 1) (hp : Portal F g z t q n i d K s)
    (hm : Marking F g z i q n) (hu : SpanAt F q u k) (hi : k ≤ n)
    (ht : Valid T) (ho : T ≤ S)
    (hv : All (Residue F g z K u T) v) :
    gaps v.2 (breadth F.ratio.val v.2) ≤
      inflation K * (paid (S) s - paid T s) + waste (4*K*F.period) := by
  obtain ⟨hs,_,hs'⟩ := hp.sizes hu hi hk
  have ht' : All (InteriorAt F g z K u) v := fun j => (hv j).1
  have hh := cut_range hm hu hp.bounded
  have hr := (g.initial_pos i).trans_le (hm.first k).1
  have hf := Graph.final_pos (g := g) F.ratio_ge i
  have hx : 27*u.2.val ≤ d/2*g.finalScale F.ratio.val i := by
    linarith only [hp.native hu hi,mul_le_mul_of_nonneg_right hp.safe hf.le,
      mul_pos F.period_pos hf]
  refine debit (fun j => (hv j).2) hk hz ?_ ht measurableSet_ball ?_ ho hr hh.1 hh.2 hs ?_
    (fun j => (enclosed h ht' j).1) (interior_size h ht')

  · intro j
    have ha := Mobius.radius_sub_le (v.2 j).center u.1 0
    rw [sub_zero,sub_zero] at ha
    have he : radius u.1 ≤ 2 := by rw [hu.center]; exact hp.bounded
    linarith only [ha,he,(enclosed h ht' j).1,hs]
  · intro j x hy
    apply mem_ball.mpr
    have he := hp.point
    rw [← hu.center] at he
    rw [he]
    refine (dist_triangle x (Atlas.chart z (v.2 j).center) (Atlas.chart z u.1)).trans_lt ?_
    have hb := (Atlas.chart_short z (v.2 j).center u.1).trans (enclosed h ht' j).1
    linarith only [mem_ball.mp hy,hb,hx]
  have h₁ := le_mul_of_one_le_left (show 0 ≤ 18 * u.2.val from
    mul_nonneg (by norm_num) u.2.property.le) hk
  linarith only [hh.1,h₁,hs',hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
