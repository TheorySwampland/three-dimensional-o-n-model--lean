module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Weight

/-! A fixed interior pair costs only its total mass. The exterior pair
uses one Jensen estimate per physical comparison edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


variable {ι κ : Type*} {J : Finset κ} {T : Finset ι} {E : Finset LatticeBond} {C : ℝ}

def spread (T : Finset ι) (p q : ι → Site) (b : ι → ℝ) : Observable :=
  ∑ j ∈ T, b j • link (p j) (q j)

def ChargeBound (ν : Bond.State) (I : Finset Site) (δ : ℝ) (E : Finset LatticeBond) (C : ℝ) :=
  ∀ p ∈ I, ∀ q ∈ I, ∀ x y : Site, mixedCov ν (link p q) (link x y) ≤
    C * ∑ e ∈ E, (mixedCov ν (bondValue 2 e) (link x y))^(1-δ)

variable (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < δ) (hu : δ < 1)
    (hc : 0 < C) (h : ChargeBound ν I δ E C)
    (x y : κ → Site) (w : κ → ℝ) (hw : ∀ j ∈ J, 0 ≤ w j)
include hν hd hu hc h hw

theorem one_source {p q : Site} (hp : p ∈ I) (hq : q ∈ I) :
    mixedCov ν (link p q) (spread J x y w) ≤ C * (∑ j ∈ J, w j)^δ *
      ∑ e ∈ E, (mixedCov ν (bondValue 2 e) (spread J x y w))^(1-δ) := by
  unfold spread
  rw [mixedCov_sum_right]
  calc
    _ ≤ ∑ j ∈ J, w j * (C * ∑ e ∈ E, (mixedCov ν (bondValue 2 e) (link (x j) (y j)))^(1-δ)) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h _ hp _ hq _ _) (hw j hj)
    _ = C * ∑ e ∈ E, ∑ j ∈ J, w j * (mixedCov ν (bondValue 2 e) (link (x j) (y j)))^(1-δ) := by
      simp only [mul_left_comm _ C,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [mixedCov_sum_right]
      exact weighted_power J w _ hw (fun j _ => edge_nonneg hν e _ _) hd hu

theorem smeared (p q : ι → Site) (b : ι → ℝ)
    (hp : ∀ i ∈ T, p i ∈ I) (hq : ∀ i ∈ T, q i ∈ I)
    (hb : ∀ i ∈ T, 0 ≤ b i) :
    mixedCov ν (spread T p q b) (spread J x y w) ≤
      (∑ i ∈ T, b i) * (C * (∑ j ∈ J, w j)^δ *
        ∑ e ∈ E, (mixedCov ν (bondValue 2 e) (spread J x y w))^(1-δ)) := by
  unfold spread
  rw [mixedCov_sum_left,Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (one_source hν hd hu hc h x y w hw (hp i hi) (hq i hi)) (hb i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
