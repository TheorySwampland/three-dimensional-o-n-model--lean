module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Wick

/-! The finite-volume signed matching estimate passes directly to
every separated table of a measured law. The uniform row bound may
depend on the table but the exponent in the bound is exactly its size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open NonGaussian (betaChi twoPoint)
open NonGaussian.Dipole (corr)
open Thermal.Infrared.Replica.Matching (charge)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Wall.Read (gain)
open Stress.Shear.Net.Quadrature (tile position_tendsto)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2}

def Estimate (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ {n : ℕ} {q : Fin n → Bool} {z : Config 2 n} {b : Fin n → ℝ} {C : ℝ},
    Function.Injective z → (∀ i, 0 ≤ b i) → 0 ≤ C →
    (∀ i, (∑ j, slot Δ q z b i j) ≤ C) →
    (∏ j, b j) * reading K Δ q z ≤ (2*C+1)^n

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hh : 0 < gain Q) :
    Estimate (normalizedKernel Q) (dimension f Q) := by
  intro n q z b C hz hb hC hr
  let a k := reciprocal (u k) (h.pos k)
  let x k := tile (a k) ∘ z
  let w k i := b i * factorAt ν S f Q (a k) (z i)
  let price k i j := if q i = q j then 0 else w k i * w k j * twoPoint ν (x k i - x k j)
  have ht (i j) : Tendsto (fun k => price k i j) atTop
      (𝓝 (2 * slot (dimension f Q) q z b i j)) := by
    by_cases he : q i = q j
    · simp only [price,slot,he,ite_true,mul_zero]
      exact tendsto_const_nhds
    have hn := hz.ne (show i ≠ j from fun h => he (congrArg q h))
    have hu := (edge_limit hν hS hf h hw hh _ _ hn).const_mul (b i*b j)
    simp only [price,slot,ite_eq_right he]
    rw [mul_left_comm (2:ℝ) (b i*b j)]
    refine hu.congr fun k => ?_
    dsimp only [x,w,a,Function.comp_apply]
    ring
  have hu : ∀ᶠ k in atTop, ∀ i, (∑ j, price k i j) ≤ 2*C+1 := by
    refine eventually_all.mpr fun i => ?_
    have hl := tendsto_finsetSum Finset.univ (fun j _ => ht i j)
    refine hl.eventually_le_const ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hr i) zero_le_two).trans_lt (lt_add_one _)
  have ha : Thermal.Length.Return.Active ν := (Wall.Read.Word.experiment hν u).active.exists.choose_spec
  refine le_of_tendsto ((reading_limit hν hS hf h _ hz q).const_mul (∏ j, b j)) ?_
  filter_upwards [hu] with k hk
  have hw' (i) : 0 ≤ w k i :=
    mul_nonneg (hb i) (mul_nonneg (mass_nonneg ..) (mul_nonneg hh.le
      (probeUnit ν S f _).property.le))
  have he := lattice ha q (x k) hw' (le_add_of_nonneg_left
    (show 0 ≤ 2*C by positivity)) hk
  rw [Fintype.card_fin] at he
  simpa only [w,Finset.prod_mul_distrib,mul_assoc] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
