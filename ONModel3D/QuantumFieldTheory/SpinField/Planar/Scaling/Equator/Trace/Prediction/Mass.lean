module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform magnetic mass for arbitrary exterior subwords

The absolute coefficients are tested on the entire doubled magnetic
configuration, including collisions. Compactness of the probe-normalized
lattice fields gives a uniform bound for this one moment. No identification
of their cluster points is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed.Construction ContactGrid
open Stress (position)
open QFTInfra.Foundation

namespace Magnetic

variable {z : Spacing → Spacing} {b : Spacing} {m : ℕ}
    {Y : Finset (Fin m → Site)} {f : (Fin m → Site) → ℝ} {g : Fin m → RealTest}
    {S : LatticeFamily} {a : ℕ → Spacing} {p : RealTest}

def Envelope (b : Spacing) (g : Fin m → RealTest) (Y : Finset (Fin m → Site))
    (f : (Fin m → Site) → ℝ) : Prop :=
  ∀ y ∈ Y, |f y| ≤ b.val ^ (3*m) * magneticWeight g (position b ∘ y)

theorem doubled (hν : HasPositiveSpinMoments ν) (z : Spacing → Spacing)
    (hc : ∀ i, HasCompactSupport ⇑(g i)) (hg : ∀ i x, 0 ≤ g i x)
    (hf : Envelope b g Y f) :
    price ν z b Y f ≤ spinGrid ν z b (fun _ => 0) (Fin.append g g) (fun _ => 1) := by
  classical
  let l : Fin m → Fin 2 := fun _ => 0
  let G (x : Fin (m+m) → Site) := b.val ^ (3*(m+m)) *
    magneticWeight (Fin.append g g) (position b ∘ x) *
    spinKernel ν z b (Fin.append l l) x
  have hs : Summable G := by
    simpa only [G,mul_assoc] using
      summable_weight b (compact_magneticWeight (append_compact hc))
        (spinKernel ν z b (Fin.append l l))
  have ht (x) : 0 ≤ G x := by
    unfold G
    rw [magneticWeight_append]
    exact mul_nonneg (mul_nonneg (pow_nonneg b.property.le _)
      (mul_nonneg (magneticWeight_nonneg hg _) (magneticWeight_nonneg hg _)))
      (spinKernel_nonneg hν z b _ _)
  let e := Fin.appendEquiv (α := Site) m m
  calc
    _ ≤ ∑ x ∈ (Y ×ˢ Y).image e, G x := by
      rw [price,polynomial_square,Finset.sum_image e.injective.injOn,Finset.sum_product]
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      have he := mul_le_mul (hf u hu) (hf v hv) (abs_nonneg _) ((abs_nonneg _).trans (hf u hu))
      change |f u| * |f v| * spinKernel ν z b (Fin.append l l) (Fin.append u v) ≤
        G (Fin.append u v)
      refine (mul_le_mul_of_nonneg_right he (spinKernel_nonneg hν z b _ _)).trans_eq ?_
      unfold G
      rw [magneticWeight_append,Nat.mul_add,pow_add]
      simp only [Function.comp_def, Fin.append_left, Fin.append_right]
      ring
    _ ≤ ∑' x, G x := hs.sum_le_tsum _ fun x _ => ht x
    _ = _ := by
      have he : Fin.append l l = fun _ => 0 := by
        funext i
        exact Fin.addCases (fun j => by rw [Fin.append_left])
          (fun j => by rw [Fin.append_right]) i
      simp only [G,spinGrid,gridSum,mul_assoc,he,one_mul]

theorem bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (g : Fin m → RealTest) (hc : ∀ i, HasCompactSupport ⇑(g i))
    (hg : ∀ i x, 0 ≤ g i x) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ {Y : Finset (Fin m → Site)} {f},
      Envelope (a j) g Y f → price ν (probeUnit ν S p) (a j) Y f ≤ A^2 := by
  let z := probeUnit ν S p
  let q : Fin (m+m) → SpinTest 2 := fun i => componentTest 0 (Fin.append g g i)
  have hb : ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, mixedMoment (law ν S z (a j)) q ≤ A^2 := by
    by_contra hn
    have hw (k : ℕ) : ∃ j : ℕ, k ≤ j ∧ ((k:ℝ)+1)^2 < mixedMoment (law ν S z (a j)) q := by
      by_contra! h
      exact hn ⟨k+1,by positivity,eventually_atTop.mpr ⟨k,h⟩⟩
    choose φ hφ he using hw
    have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
    have hv : Vanishing (a ∘ φ) := ha.comp ht
    obtain ⟨k,μ,hk,hl,_⟩ := probe_extract hν hS hp hv
    have hu : Tendsto (fun j => (k j:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
    obtain ⟨j,h₁,h₂⟩ := ((((hl.2 _ q).2.2).eventually_lt_const (lt_add_one _)).and
      (hu.eventually_gt_atTop (mixedMoment μ q))).exists
    change mixedMoment (law ν S z (a (φ (k j)))) q < _ at h₁
    nlinarith only [h₁,h₂,he (k j),Nat.cast_nonneg (α := ℝ) (k j),sq_nonneg (k j : ℝ)]
  obtain ⟨A,hA,hb'⟩ := hb
  refine ⟨A,hA,?_⟩
  filter_upwards [hb'] with j hj Y f hf
  exact (doubled (Mesh.input_of_free hν).positive z hc hg hf).trans
    ((magnetic_moment ν hS z (a j) (fun _ => 0) (append_compact hc)).symm.le.trans hj)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
