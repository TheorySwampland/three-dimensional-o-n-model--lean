module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Slanted.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Bound
import Mathlib.Tactic.Ring

/-! # Closing the unfolded slanted plates in ordinary time -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Slanted

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Slanted wide Transverse Horizontal)
open Light.Slab.Plate (Bounded total)
open Light.Slab.Plate.Slanted (Fits FullPath frame ordinaryStart transverseStart)
open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band) {n : ℕ} {b : ℕ+}

/-- The two strip readings of one probe within an ordinary time block. -/
def part (E : Slanted n) (T : ℕ+) (h R : ℕ) (τ : ℤ) (k : ℕ) (x : FullPath n T b) : ℂ :=
  forward β E T h R k (frame x (ordinaryStart τ h R k) (6*R)) *
    backward β E T h R k (frame x (transverseStart τ h R k) (h-8*R))

private theorem bounded_frame (T : ℕ+) (q : ℝ) (t : ℤ) (l : ℕ)
    (f : (Fin (l+1) → Flat.Layer n (wide T) b) → ℂ)
    (hf : ‖Chess.openPath (Strip.Flat.layer β n (wide T) b) l f‖ ≤ Real.exp (l*q)) :
    Bounded (Strip.Tilt.drifting β n (wide T) b) q t l (fun x => f (frame x t l)) := by
  let G (x : Fin (l+1) → Flat.Layer n (wide T) b) :=
    f (fun i => Tilt.drift n (wide T) b (i.val : ℤ) (x i))
  refine Bounded.of_read G (fun _ => rfl) ?_
  rw [Strip.Tilt.drifting_open_norm]
  have he : (fun z : Fin (l+1) → Flat.Layer n (wide T) b =>
      G (fun i => Tilt.drift n (wide T) b (-(i.val : ℤ)) (z i))) = f := by
    funext z
    apply congrArg f
    funext i
    rw [Tilt.drift_add, add_neg_cancel, Tilt.drift_zero]
  rwa [he]

variable {h R : ℕ} {I : Type*} {S : Finset I} {F : I → Slanted n}

/-- Bound the closed ordinary-time experiment after unfolding every forward
and reflected slanted strip. -/
theorem Fits.straight_bound (hfit : Fits S F b h R) (T : ℕ+) (hr : 2 ≤ R)
    (hh : 32*R ≤ h) (hT : 2*h ≤ T.val) (p : ℕ) (hp : 0 < p) (hlen : p*h = T.val) (τ : ℤ)
    {r N : ℕ} {a : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) (price : Strip.Band.Price β n r N a)
    (hb : r ≤ b.val) (hbN : b.val ≤ N) (hwideN : 2*T.val ≤ N) :
    ‖total (Strip.Tilt.drifting β n (wide T) b)
      (fun x => ∏ i ∈ S, ∏ k : Fin p, part β (F i) T h R τ k.val x)‖ ≤
      Real.exp (T.val*((wide T).val*(b.val*a))) := by
  let D := Strip.Tilt.drifting β n (wide T) b
  let q : ℝ := (wide T).val*(b.val*a)
  have hD (u v : Flat.Layer n (wide T) b) : D u v ≠ 0 :=
    Strip.Cycle.layer_ne_zero β n (wide T) b u (Tilt.drift n (wide T) b 1 v)
  have hwide : r ≤ (wide T).val := by change r ≤ 2*T.val; omega
  have hnormD : ‖D‖ ≤ Real.exp q := by
    have he := Strip.Tilt.drifting_power β n (wide T) b 1
    rw [pow_one, pow_one, Nat.cast_one] at he
    dsimp only [D]
    rw [he, CStarRing.norm_mul_mem_unitary _ (Tilt.driftPerm_unitary n (wide T) b 1)]
    exact price.norm_flat hr₀ (wide T) b hwide hwideN hb hbN
  let f (k : ℕ) (x : FullPath n T b) := ∏ i ∈ S, part β (F i) T h R τ k x
  have hblock (k : ℕ) : Bounded D q (ordinaryStart τ h R k) (h-R) (f k) := by
    let u := ordinaryStart τ h R k
    let v := transverseStart τ h R k
    have hf := bounded_frame β T q u (6*R) (fun x => ∏ i ∈ S, forward β (F i) T h R k x)
      (Fits.forward_bound β hfit T hr hh hT k hr₀ hrR price hb hbN hwideN)
    have hg := bounded_frame β T q v (h-8*R) (fun x => ∏ i ∈ S, backward β (F i) T h R k x)
      (Fits.backward_bound β hfit T hr hh hT k hr₀ hrR price hb hbN hwideN)
    have hblank := Bounded.blank (N := T.val) hD hnormD (u+(6*R:ℕ)) R
    have hv : v = u+(6*R+R:ℕ) := by
      unfold u v ordinaryStart transverseStart
      push_cast
      ring
    have hjoined := (hf.mul hblank rfl).mul hg hv
    have hlen' : 6*R+R+(h-8*R) = h-R := by omega
    rw [mul_one, hlen'] at hjoined
    convert hjoined using 1
    funext x
    unfold f part
    exact Finset.prod_mul_distrib
  let u := ordinaryStart τ h R 0
  have hu (k : ℕ) : ordinaryStart τ h R k = u+((k*h:ℕ):ℤ) := by
    simp [u, ordinaryStart, Nat.cast_mul]
    ring
  have hwhole (k : ℕ) : Bounded D q (u+((k*h:ℕ):ℤ)) h (f k) := by
    have hres := (hblock k).mul
      (Bounded.blank (N := T.val) hD hnormD (ordinaryStart τ h R k+(h-R:ℕ)) R) rfl
    rw [mul_one, Nat.sub_add_cancel (show R ≤ h by omega), hu] at hres
    exact hres
  let t := p-1
  have ht : t+1 = p := by dsimp [t]; omega
  have hfirst := Bounded.iterate hD hnormD f u h t (fun i _ => hwhole i)
  have hlast := hblock t
  rw [hu] at hlast
  have hbody := hfirst.mul hlast rfl
  have hlength : t*h+(h-R)+R = T.val := by
    rw [Nat.add_assoc, Nat.sub_add_cancel (show R ≤ h by omega), ← Nat.succ_mul]
    change (t+1)*h = T.val
    rw [ht, hlen]
  have hprod : ((∏ k ∈ Finset.range t, f k) * f t) =
      fun x => ∏ i ∈ S, ∏ k : Fin p, part β (F i) T h R τ k.val x := by
    rw [← Finset.prod_range_succ, ht]
    funext x
    simp only [Finset.prod_apply, f]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_range _
  rw [hprod] at hbody
  refine hbody.trace hD hlength fun A => ?_
  let r₀ : ℕ+ := ⟨R, by omega⟩
  have hRN : R ≤ N := by omega
  have htrace := price.flat r₀ (wide T) b hrR hRN hwide hwideN hb hbN
  have hA := Strip.Tilt.drifting_power_trace β n (wide T) b R A
  refine hA.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg A))
  change (Strip.Flat.layer β n (wide T) b ^ r₀.val).trace.re ≤ Real.exp (R*q)
  rw [Strip.Flat.trace_re]
  exact htrace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Slanted
end
