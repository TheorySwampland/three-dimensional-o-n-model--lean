module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Ready

/-! # Uniform report size for coarser pairs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology

variable {ν : Grid.Law} {α κ A a D q : ℝ} {k : ℕ}

/-- The cost of all windows can be compared with the report count
at the finest fraction. A coarser grid only reduces its depth. -/
theorem ready (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 < A) (hsize : κ * A * 3 < 1)
    (ha : 0 ≤ a) (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∀ᶠ m : ℕ in atTop, ∀ (g : ℕ → ℝ) (N : Nets), N.k = k → ∀ n : ℕ,
      N.Scheduled g A n m → reportScale α κ m ≤ g m → 65536 ≤ depth A (g m) →
      let L := reportSize α m
      let M := depth A (g m)
      Chain.Variation.ModestAt W N.k (L:ℝ) ∧ PriceAt N.k W L ∧
      (∀ b, 65536 ≤ N.depth b) ∧
      (∀ b, N.depth b ≤ Real.exp (L:ℝ)) ∧
      (∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L:ℝ)) ∧
      Real.exp (-(L:ℝ)) ≤ D * M ^ q * Real.exp (-(a * M)) := by
  have hL : Tendsto (fun m => (reportSize α m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_size hp.alpha)
  filter_upwards [eventually_fits W k hp hA hsize ha (le_refl 1) (le_refl 0),
    hL.eventually (Chain.Variation.modest W hk)]
    with m hm hmod g N hk' n hs hlow hmin
  obtain ⟨_,hu,hc,he,hprice⟩ := hm
  have hd := depth_upper hA.le hs.adjacent hlow
  have heb (b) := (hs.depth_upper hA.le b).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4))
  rw [hk']
  refine ⟨hmod,hprice,fun b => hmin.trans (hs.depth_lower hA.le b),
    fun b => (heb b).trans hu,fun b => ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (N.depth_one b)) (heb b) 3)
      (patchCapacity_pos k).le).trans hc
  rw [Real.rpow_zero,one_mul,one_mul] at he
  refine (he.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd ha)))).trans ?_
  exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hD
    (Real.one_le_rpow (hs.one hA.le) hq))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
