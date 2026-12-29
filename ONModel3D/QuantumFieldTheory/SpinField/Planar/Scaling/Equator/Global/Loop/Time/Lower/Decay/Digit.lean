module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Finite

/-! Small information in the full angular record yields a uniform
covariance bound on the actual finite digit matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay

open Filter UniqueCFT.Entropy
open scoped Topology

theorem covariance_of_record {l : Filter ℕ} {P Q : Light.Patch} {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ i in l, ∀ᶠ n in atTop,
      Disjoint (P i n) (Q i n) ∧ P i n ∪ Q i n ⊆ Plane.layer n ∧
        Partition.info (Plane.record n) ∅ (P i n) (Q i n) ≤ (ε/4)^2/54) :
    Splitting.CovBound (Light.mesh l) P Q ε := by
  let η := ε/4
  have hη : 0 < η := div_pos he (by norm_num)
  have hs : 4*η = ε := by dsimp only [η]; ring
  rw [← hs]
  apply covBound_of_real
  apply Light.eventually_mesh.mpr
  filter_upwards [h] with i hi
  filter_upwards [hi] with n hn
  obtain ⟨hd,hfit,hinfo⟩ := hn
  have hl := Light.Patch.limit (A := P) (C := Q) i n hd
    (Finset.subset_union_left.trans hfit) (Finset.subset_union_right.trans hfit)
  have ht : Partition.info (Plane.record n) ∅ (P i n) (Q i n) < η^2/27 := by
    refine hinfo.trans_lt ?_
    change η^2/54 < η^2/27
    linarith only [sq_pos_of_pos hη]
  filter_upwards [hl.eventually_le_const ht] with k hk X Y hX hY
  exact real_of_information (P.joint Q (i,n,k)) (Light.Patch.positive _ _ _)
    (Light.Patch.normalized _ _ _) hη.le hk X Y hX hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay
end
