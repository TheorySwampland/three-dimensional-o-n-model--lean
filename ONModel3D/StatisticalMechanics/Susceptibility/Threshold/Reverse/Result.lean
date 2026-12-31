module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Wall
public import Mathlib.Order.Filter.Curry

/-! From the small exterior insertion to the second use of odd
propagation. K is the outer limit. On the inside each magnetic spacing
uses the same signed lattice reading for both conditional expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse

open Filter MeasureTheory Direction
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
open Detect (Row freeCube)
open Heated.Rigid.Truncate (high)
open Synchronous (Reading)
open Determinant (predict)
open scoped Topology ENNReal

variable {ι : Type*} {l : Filter ι} {β : ℝ} {ν : Law} {P : ℕ}

private theorem compare {x y u v C : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (hu : 0 < u) (hv : 0 < v) (hd : u ≤ C * v) :
    x / v ≤ y / u * C := by
  rw [div_le_iff₀ hv,mul_assoc]
  refine h.trans ?_
  exact (div_mul_cancel₀ y hu.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hd (div_nonneg (hx.trans h) hu.le))

variable {s : ι → ℕ} {B : ι → Reading} {w : ι → ℕ → ℝ}

/-- The radius of the first exterior ball is Ks. The new wall radius is
2Ks and the enclosing free cube has radius 8 times the wall radius.
The sixth moment matches the finite-box odd propagation estimate. -/
theorem vector (hν : Row β ν) (hs : ∀ᶠ i in l, 0 < s i)
    (hw : ∀ᶠ q : ℕ × ι in atTop.curry l,
      0 < w q.2 (q.1*s q.2) ∧ 0 < w q.2 (2*q.1*s q.2))
    (hd : ∃ C : ℝ, ∀ᶠ q : ℕ × ι in atTop.curry l,
      w q.2 (q.1*s q.2) ≤ C * w q.2 (2*q.1*s q.2))
    (hx : ∀ᶠ q : ℕ × ι in atTop.curry l,
      DependsOn (B q.2) (box (2*q.1*s q.2) : Set Site))
    (hh : ∃ C : ℝ, ∀ᶠ q : ℕ × ι in atTop.curry l,
      high β P (B q.2) (2*q.1*s q.2) ≤ C * w q.2 (2*q.1*s q.2))
    (hP : 12 ≤ P)
    (ht : Tendsto (fun q : ℕ × ι =>
      Projection.D ν (B q.2) ((q.1*s q.2 : ℕ):ℝ) / w q.2 (q.1*s q.2))
        (atTop.curry l) (𝓝 0)) :
    Tendsto (fun q : ℕ × ι => moment (freeCube β (2*(2*q.1*s q.2))) 6
      (predict β (box (2*q.1*s q.2-1)) (B q.2)) / w q.2 (2*q.1*s q.2))
        (atTop.curry l) (𝓝 0) := by
  let r (q : ℕ × ι) := q.1*s q.2
  let n (q : ℕ × ι) := 2*q.1*s q.2
  have hr : Tendsto r (atTop.curry l) atTop := by
    refine tendsto_atTop.mpr fun N => eventually_curry_iff.mpr ?_
    filter_upwards [eventually_ge_atTop N] with K hK
    exact hs.mono fun i hi => hK.trans (Nat.le_mul_of_pos_right K hi)
  have hne (q : ℕ × ι) : r q ≤ n q := by
    unfold r n
    rw [mul_assoc]
    omega
  have hn := tendsto_atTop_mono hne hr
  obtain ⟨C,hC⟩ := hd
  have hz := ht.mul_const C
  rw [zero_mul] at hz
  have hv : Tendsto (fun q : ℕ × ι => moment ν 2
      (predict β (box (n q-1)) (B q.2)) / w q.2 (n q)) (atTop.curry l) (𝓝 0) := by
    refine squeeze_zero' (hw.mono fun _ h => div_nonneg ENNReal.toReal_nonneg h.2.le) ?_ hz
    filter_upwards [hr.eventually (eventually_gt_atTop 0),hw,hC] with q hq h he
    exact compare ENNReal.toReal_nonneg (wall_le hν.gibbs hq (hne q) (B q.2)) h.1 h.2 he
  have hl := wall (k := 5) (n := n) (R := fun q => 2*n q) (X := fun q => B q.2)
    (w := fun q => w q.2 (n q)) (P := P) hν hn (.of_forall fun q => by omega)
    hx (hw.mono fun _ h => h.2) (by decide) (by omega) hh hv
  simpa only [Nat.cast_ofNat, show ((5+1:ℕ):ℝ≥0∞) = 6 by norm_num] using hl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse
end
