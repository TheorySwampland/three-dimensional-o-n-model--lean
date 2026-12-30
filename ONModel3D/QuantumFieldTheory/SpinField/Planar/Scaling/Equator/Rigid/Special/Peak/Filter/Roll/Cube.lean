module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Roll.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three line averages give uniform prediction control of the scalar
and its scaled gradient, with arbitrarily small error in the remote mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Roll

open Filter Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Displacement (step step_mem add_mem negative_mem InBox)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_zero shift_smul shift_sub shift_shift shift_comm)
open scoped Topology

variable {ν : Grid.Law} {s U : ℝ} {X Y : Observable} {r m n l : ℕ} {k i : Fin 3}

open Displacement (rate rate_pos mirror_antitone)
open Shell (mirror)

def block (m : ℕ) (X : Observable) := line 0 m (line 1 m (line 2 m X))

theorem block_bounded (hX : IsBoundedObservable X) (m : ℕ) :
    IsBoundedObservable (block m X) := bounded (bounded (bounded hX _ _) _ _) _ _

theorem block_inside (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X) (m : ℕ) :
    InBox ν (r+m+m+m) (block m X) :=
  inside hν (inside hν (inside hν hX _ _) _ _) _ _

theorem stable (ht : Current.BoundedTwist) (hU : 0 < U) :
    ∃ D > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 3*r ≤ n → ∀ X,
      IsBoundedObservable X → DependsOn X (box r : Set Site) →
      prediction X r ≤ U → Stable r n D X := by
  obtain ⟨b,C,A,hC⟩ := Displacement.Posterior.costs ht
  obtain ⟨B,hB,hb⟩ := predictionComparison ht
  have hp := hC.pos
  refine ⟨B*(C*U),by positivity,?_⟩
  have hlarge : Tendsto (fun r : ℕ => 3*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by decide)) tendsto_id
  filter_upwards [hlarge.eventually hb,eventually_ge_atTop b] with r hr hr' n hn X hX hx hprice z hz
  have hbox := (Displacement.inBox_bounded _ hX hx).move Threshold.free_at_chi hz
  have hp' := hr _ (hX.translate z) (dependsOn_box_mono (by omega) hbox.dependsOn) n hn
  exact hp'.trans (mul_le_mul_of_nonneg_left
    ((Gap.Screen.Flow.push_prediction hC hr' hz ⟨hX,hx⟩).trans
      (mul_le_mul_of_nonneg_left hprice hp.le)) hB.le)

theorem Stable.block_price (h : Stable r n U X) (hX : IsBoundedObservable X)
    (hm : 0 < m) (hl : 3*m+1 ≤ r) : prediction (block m X) n ≤ U := by
  have h₂ := h.line hX 2 hm (by omega : 2*m+1+m ≤ r)
  have h₁ := h₂.line (bounded hX _ _) 1 hm (by omega : m+1+m ≤ 2*m+1)
  exact (h₁.line (bounded (bounded hX _ _) _ _) 0 hm (by omega : 0+m ≤ m+1)).price

private theorem grad_bd (hX : IsBoundedObservable X) (s : ℝ) (i : Fin 3) :
    IsBoundedObservable (grad s X i) := by
  rw [grad_apply]
  exact ((hX.translate _).sub (hX.translate _)).smul _

theorem Stable.grad_price (h : Stable r n U X) (hX : IsBoundedObservable X)
    (hm : 0 < m) (hl : 3*m+1 ≤ r) (hs : 0 ≤ s) (i : Fin 3) :
    prediction (grad s (block m X) i) n ≤ 2*(s/m)*U := by
  have h₂ := h.line hX 2 hm (by omega : 2*m+1+m ≤ r)
  have h₁ := h₂.line (bounded hX _ _) 1 hm (by omega : m+1+m ≤ 2*m+1)
  unfold block
  fin_cases i
  · exact (h₁.slope (bounded (bounded hX _ _) _ _) 0 hs (by omega : 0+m+1 ≤ m+1)).price
  · rw [commute]
    have ht := h₂.slope (bounded hX _ _) 1 hs (by omega : m+m+1 ≤ 2*m+1)
    exact (ht.line (grad_bd (bounded (bounded hX 2 m) 1 m) s 1) 0 hm (by omega : 0+m ≤ m)).price
  rw [commute,commute]
  have ht := h.slope hX 2 hs (by omega : 2*m+m+1 ≤ r)
  have hu := ht.line (grad_bd (bounded hX 2 m) s 2) 1 hm (by omega : m+m ≤ 2*m)
  exact (hu.line (bounded (grad_bd (bounded hX 2 m) s 2) 1 m) 0 hm (by omega : 0+m ≤ m)).price

theorem close (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (hU : 0 < U) :
    ∃ D > (0:ℝ), ∀ {n r m q : ℕ}, 0 < n → 2*r ≤ n → 18*n ≤ q → 0 < m → 3*m+1 ≤ r →
      ∀ {X : Observable}, IsBoundedObservable X → InBox ν r X → Stable r n U X →
      mirror ν (X-block m X) q ≤ D*((m:ℝ)/n) := by
  obtain ⟨C,hC,hc⟩ := Shell.mirror_bound_of_twist hν ht
  have hp := rate_pos
  refine ⟨9*rate*(C*U),by positivity,fun {n r m q} hn hr hq hm hl {X} hX hx h => ?_⟩
  let B := (3*rate*m/q)*(C*U)
  have err {Y} (hi : InBox ν n Y) (hb : prediction Y n ≤ U) (k : Fin 3) :
      mirror ν (Y-line k m Y) q ≤ B := by
    have hw := hc _ hn _ hi.measurable hi.memLp hi.dependsOn (q/2) (by omega)
    have ha := Displacement.average_error hν hi (by omega : 8*n ≤ q) (by omega : 8*m ≤ q)
      (by omega) (Finset.nonempty_range_iff.mpr hm.ne')
      (f := fun r => r • step k) (fun _ hi => segment k (Finset.mem_range.mp hi).le)
    exact ha.trans (mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_left hb hC.le)) (by positivity))
  have h₂ := h.line hX 2 hm (by omega : 2*m+1+m ≤ r)
  have h₁ := h₂.line (bounded hX _ _) 1 hm (by omega : m+1+m ≤ 2*m+1)
  have hx₂ := inside hν hx 2 m
  have hx₁ := inside hν hx₂ 1 m
  have hx₀ := inside hν hx₁ 0 m
  have e₂ := err (hx.enlarge (by omega)) h.price 2
  have e₁ := err (hx₂.enlarge (by omega)) h₂.price 1
  have e₀ := err (hx₁.enlarge (by omega)) h₁.price 0
  have h₃ := Displacement.add_le hν
    ((hx.enlarge (by omega : r ≤ q)).sub (hx₂.enlarge (by omega)))
    ((hx₂.enlarge (by omega)).sub (hx₁.enlarge (by omega)))
  rw [sub_add_sub_cancel] at h₃
  have h₄ := Displacement.add_le hν
    ((hx.enlarge (by omega : r ≤ q)).sub (hx₁.enlarge (by omega)))
    ((hx₁.enlarge (by omega)).sub (hx₀.enlarge (by omega)))
  rw [sub_add_sub_cancel] at h₄
  refine (h₄.trans (add_le_add (h₃.trans (add_le_add e₂ e₁)) e₀)).trans ?_
  calc
    B+B+B = 9*rate*(C*U)*((m:ℝ)/q) := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg m) (Nat.cast_pos.mpr hn)
        (Nat.cast_le.mpr (by omega))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Roll
end
