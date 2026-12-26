module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-! A common finite sampling set for both tests. Normalizing the product
weights preserves the support of each coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical

variable {k : ℕ} {Y : Tests} {W : Plan}

theorem slice (k : ℕ) (hy : Good Y) : ∃ M, Slice k Y M := by
  choose R hR using fun l =>
    OrderedPhase.exists_sample_box (inverseMesh (Sample.step k)) (Y l) (hy l).1
  refine ⟨Finset.univ.biUnion (fun l => box (R l)), ?_⟩
  intro l x hx
  have hz := hR l x (fun hm => hx (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hm⟩))
  have he : OrderedPhase.samplePoint (inverseMesh (Sample.step k)) x = point k x :=
    samplePoint_inverseMesh (Sample.step k) x
  rw [he] at hz
  change (Sample.step k).val^3 * Y l (point k x) = 0
  rw [hz, mul_zero]

theorem sum_coeff {M : Finset Site} (hm : Slice k Y M) :
    ∑ i ∈ M ×ˢ M, coeff k Y i = total k Y := by
  have h (l : Fin 2) :
      ∑ x ∈ M, Sample.weights k Y l x = gridMass (Sample.step k) (Y l) :=
    (tsum_eq_sum (hm l)).symm
  rw [Finset.sum_product, total, ← h 0, ← h 1, Finset.sum_mul]
  simp only [coeff, Finset.mul_sum]

theorem sample (hy : Good Y) (ht : 0 < total k Y) : ∃ W, Samples k Y W := by
  obtain ⟨M,hm⟩ := slice k hy
  have hn (l : Fin 2) (x : Site) : 0 ≤ Sample.weights k Y l x :=
    mul_nonneg (pow_nonneg (Sample.step k).property.le _) ((hy l).2.1 _)
  refine ⟨⟨M ×ˢ M, fun i => coeff k Y i / total k Y, ?_, ?_⟩, M, hm, rfl, rfl⟩
  · exact fun i _ => div_nonneg (mul_nonneg (hn 0 i.1) (hn 1 i.2)) ht.le
  · rw [← Finset.sum_div, sum_coeff hm, div_self ht.ne']

theorem Samples.inside (hs : Samples k Y W) : W.Inside k (region Y) := by
  obtain ⟨_, _, _, hw⟩ := hs
  intro i _ hi
  simp only [hw] at hi
  have hc : coeff k Y i ≠ 0 := fun h => hi (by rw [h, zero_div])
  have mem (l : Fin 2) (x : Site) (hx : Sample.weights k Y l x ≠ 0) :
      point k x ∈ tsupport ⇑(Y l) :=
    subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hx))
  exact ⟨mem 0 i.1 (left_ne_zero_of_mul hc), mem 1 i.2 (right_ne_zero_of_mul hc)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
