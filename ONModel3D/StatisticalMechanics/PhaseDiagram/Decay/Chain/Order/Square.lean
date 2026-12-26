module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Drop

/-! The normalized auxiliary square and the odd-cardinality cancellation for an
arbitrary subset of double labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R : ℕ} {o v : Fin n} {D : Finset (Fin n)} {f : Fin n → Fin N → ℝ} {g : Fin N → ℝ}

theorem word_square (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (h0 : f o = 0)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (hcf : ∀ k, 1 ≤ skew i g (f k))
    (x : Fin n → Site) (hv : v ≠ o) :
    double i j ν R * Circle.word i j ν R f x Finset.univ {o,v} ≤
      Circle.word i j ν R f x (Circle.others o) {v} + double i j ν R *
        Circle.word i j ν R (Function.update f o g) x Finset.univ {o,v} := by
  have he : Finset.univ \ ({o,v} : Finset (Fin n)) = Circle.others o \ {v} := by
    ext l
    simp [Circle.others]
  have hd := Growth.double_pos h hij R
  have h1 := Circle.read_square h hij hf h0 hg one_pos hcf x hv
  rw [one_pow,inv_one,one_mul] at h1
  simp only [Circle.word,he,Finset.card_pair hv.symm,Finset.card_singleton,pow_one,sq,← mul_assoc,
    ← mul_div_assoc]
  rw [mul_comm (double i j ν R) _,mul_div_mul_right _ _ hd.ne',
    mul_comm (double i j ν R) _,mul_div_mul_right _ _ hd.ne',← add_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem word_zero (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (ho : Odd (n + D.card)) :
    Circle.word i j ν R f x Finset.univ D = 0 := by
  have hs : Odd (Circle.seats (Finset.univ : Finset (Fin n)) D).card := by
    rwa [Circle.card_seats,Finset.card_univ,Fintype.card_fin]
  have he (m : ℕ) : Circle.tour_pack h i j m f x Finset.univ D = 0 :=
    Circle.wire_odd (Circle.strength h m) _ _ hs
  have ht := Circle.tendsto_pack h hij f x Finset.univ D
  rw [Circle.word,tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m => (he m).symm),zero_div]

theorem product_one {o : Fin n} {D : Finset (Fin n)} (d : ℝ) (ho : o ∈ D) :
    ∏ k ∈ D, (if k = o then d else 1) = d := by
  rw [Finset.prod_eq_single_of_mem o ho]
  · simp
  · exact fun _ _ hk => ite_eq_right hk

theorem product_skip {o : Fin n} {D : Finset (Fin n)} (d : ℝ) (ho : o ∉ D) :
    ∏ k ∈ D, (if k = o then d else 1) = 1 :=
  Finset.prod_eq_one fun k hk => ite_eq_right (fun e : k = o => ho (e ▸ hk))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
