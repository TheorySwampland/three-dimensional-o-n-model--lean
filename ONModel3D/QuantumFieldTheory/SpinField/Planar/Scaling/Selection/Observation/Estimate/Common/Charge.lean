module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Channel
import Mathlib.Tactic.Choose

/-! Use the actual local mesh observable on each shell. Its free
tensor prediction enters only at the two boundary scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Cover Stress.Fixed MeasureTheory
open Speed (spacing)
open Thermal.Dose.Transport (magnet_pos)

variable {ν : Law} {J m : ℕ} {A D η s h t B : ℝ} {U : Raw}

def Prepared (ν : Law) (U : Raw) (t s : ℝ) (m : ℕ) (B : ℝ) : Prop :=
  ∀ d, ∀ z ∈ offsets (spacing t) m (horizon (spacing t) s) d,
    ∃ r C, Construction.Mesh.Local ν U r C ∧
      (∀ i j, IsBoundedObservable (fun σ => U σ i j)) ∧
      r + 1 ≤ reach t d ∧ Ward.price₃ U (instant t d) ≤ B

theorem allowance_nonneg (hν : IsFreeBoundaryState betaChi ν)
    {n H : ℕ} {K N : ℝ} {a : Spacing} {l : Fin n → Fin 2} {x : Fin n → Site}
    (hj : 4096 ≤ J) (hH : 32*J ≤ H) (hD : 0 < D) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    0 ≤ allowance ν a J H D K N l x := by
  have ht := (step_bounds hj hH).1
  have hx := (NonGaussian.Mesh.input_of_free hν).positive n l x
  have hm := magnet_pos hν (show 0 < stepRadius H J by omega)
  have hu := magnet_pos hν (Nat.mul_pos (by omega : 0 < J) (show 0 < stepRadius H J by omega))
  have ha : 0 < a.val := a.property
  unfold allowance mass
  positivity

def Charged (ν : Law) (U : Raw) (t s : ℝ) (m J : ℕ) (A D η : ℝ) (b : Template) : Prop :=
  let a := spacing t
  let M := horizon a s
  ∀ {n k H : ℕ} {K N : ℝ} {l : Fin n → Fin 2} {x : Fin n → Site}
    {v : Flow n} (hn : 0 < n) (j : Fin n) {z : Site},
    let d := (unpack k).1
    let c := (unpack k).2
    k ∈ levels a m M → z ∈ offsets a m M d →
    Layout m H M x → a.val * H ≤ 1 → Plateau a H x (v x) →
    1 ≤ K → (∀ i, a.val * ‖x i‖ ≤ K/4) →
    1 ≤ N → |mask a m M hn v x j k z| ≤ N →
    |radius a d ^ 3 * length a d c *
        (mask a m M hn v x j k z * moment ν l x (observable a U c) (x j + z)) -
        b d c z * spinMoment ν l x| ≤
      A * allowance ν a J H D K N l x *
        ((price U (instant t d) + s^η) * Real.exp (-(η/2)*(k * interval)))

theorem Uniform.charge (hu : Uniform ν J A D η) (hν : IsFreeBoundaryState betaChi ν)
    (hj : 4096 ≤ J) (hA : 0 < A) (hD : 0 < D) (hη : 0 < η)
    (u : Sizes (spacing t) s h m) (hm : 16*J ≤ m) (hB : 0 < B)
    (hU : Prepared ν U t s m B) :
    ∃ b, Charged ν U t s m J (A * fee B η) D η b := by
  let a := spacing t
  let M := horizon a s
  have hread (d : ℤ) (c : Channel) (z : Site) (hz : z ∈ offsets a m M d) :
      IsScalarProbe (observable a U c) ∧
      DependsOn (observable a U c) (box (reach t d) : Set Site) ∧
      (∫ σ, observable a U c σ ∂ν.toMeasure) = 0 ∧ Ward.price₃ U (instant t d) ≤ B := by
    obtain ⟨r,C,hr,hv,hh,hp⟩ := hU d z hz
    exact ⟨Ward.scalar hν hr hv a c,
      (Ward.support hν hr a c).mono (Finset.coe_subset.mpr (Cut.box_subset hh)),
      Ward.centered hν hr a c,hp⟩
  have hraw (d : ℤ) (c : Channel) (z : Site) (hz : z ∈ offsets a m M d) :=
    hu u hm hz (hread d c z hz).1 (hread d c z hz).2.1 (hread d c z hz).2.2.1
  choose! b hb using hraw
  refine ⟨fun d c z => radius a d ^ 3 * length a d c * (gain a m s d c z * b d c z),?_⟩
  intro n k H K N l x v hn j z d c hk hz p ha hv hK hx hN hmask
  have hC := allowance_nonneg (a := a) (l := l) (x := x) hν hj (p.large_step hj hm).2 hD hK hN
  have hs := u.positive
  have hp := price_nonneg U (instant t d)
  have hf := fee_pos hB η
  by_cases hc : Active s d c
  · have ht := hb d c z hz (l := l) (v := v) hn j rfl p ha hv hK hx hN hmask
    have hw := physical_price hs hη hB (hread d c z hz).2.2.2 hz hc (Cover.shift hk).2
    have hr : 0 < radius a d := lt_of_lt_of_le a.property (le_max_left ..)
    have hl := length_pos a d c
    rw [mul_assoc (radius a d ^ 3 * length a d c),← mul_sub,abs_mul,abs_of_pos (mul_pos (pow_pos hr 3) hl)]
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_)
      ((mul_le_mul_of_nonneg_left hw (mul_nonneg hA.le hC)).trans_eq ?_)
    · ring
    · ring
  obtain ⟨hm₀,hg₀⟩ := inactive (v := v) u p hn hz hc j
  have he : gain a m s d c z = 0 := hg₀
  simp only [hm₀,he,zero_mul,mul_zero,sub_zero,abs_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
