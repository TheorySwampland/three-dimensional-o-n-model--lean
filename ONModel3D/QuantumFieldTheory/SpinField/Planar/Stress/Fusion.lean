module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge.Result

/-!
# The lowest magnetic term of a contracted three-point cluster

The two charge orientations have independent four-point coefficients.
Their mean multiplies the magnetic point in the dot-product unit. Only
the two additional magnetic factors must be removed when returning to
the real component normalization of the given kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion

open Critical Critical.Interaction Scaling Scaling.Collision Filter MeasureTheory
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open scoped Topology


namespace Cartesian

variable {n : ℕ} {u v : Point 2} {y : Config 2 n} {A B Δ : ℝ} {G : Fold.Words}

theorem combine_limit (i : Fin 2) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons 0 y))
    (hA : ∀ P N : List (Point 2), (0 :: (P ++ N)).Nodup →
      Tendsto (fun s : ℝ => s ^ (2 * Δ) * G (0 :: (s • u) :: P) ((s • v) :: N))
        (𝓝[>] 0) (𝓝 (A * G (0 :: P) N)))
    (hB : ∀ P N : List (Point 2), (0 :: (P ++ N)).Nodup →
      Tendsto (fun s : ℝ => s ^ (2 * Δ) * G (0 :: (s • v) :: P) ((s • u) :: N))
        (𝓝[>] 0) (𝓝 (B * G (0 :: P) N))) :
    Tendsto (fun s : ℝ => s ^ (2 * Δ) * combine i l y (contracted G 0 (s • u) (s • v)))
      (𝓝[>] 0) (𝓝 ((A + B) / 2 * combine i l y (central G 0))) := by
  simp only [combine, Finset.mul_sum]
  refine tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun b _ => ?_
  have hs := group_nodup hi b t
  have ht := (((hA _ _ hs).add (hB _ _ hs)).div_const 2).const_mul (weight i l t b).re
  rw [show (weight i l t b).re *
    ((A * G (0 :: group y b t) (group y b (!t)) +
      B * G (0 :: group y b t) (group y b (!t))) / 2) =
      (A + B) / 2 * ((weight i l t b).re * central G 0 (group y b t) (group y b (!t))) by
    rw [central]; ring] at ht
  refine ht.congr fun s => ?_
  rw [contracted]
  ring

end Cartesian

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

/-- The normalized charged projection determines one real magnetic
coefficient. It works simultaneously for every Cartesian exterior. -/
theorem Charge.Channel.magnetic (hc : Charge.Channel ν z K Δ c) (hk : Conformal K Δ)
    (hK : ∀ l y, Function.Injective y → ContinuousAt (K 4 l) y) : Magnetic K Δ := by
  intro i u v hu hv huv
  obtain ⟨A, hA⟩ := hc.fusion hk hK hu hv huv
  obtain ⟨B, hB⟩ := hc.fusion hk hK hv hu huv.symm
  refine ⟨(A + B) / 2 / c ^ 2, fun n l y hi => ?_⟩
  have ht := (Cartesian.combine_limit i l hi hA hB).div_const (c ^ (n + 3))
  have hpos := hc.pos
  have he (r : ℝ) :
      (A + B) / 2 * (c ^ (n + 1) * r) / c ^ (n + 3) = (A + B) / 2 / c ^ 2 * r := by
    rw [show n + 3 = n + 1 + 2 from rfl, pow_add c (n + 1) 2]
    field_simp
  rw [← Cartesian.single_kernel hc i l hi, he] at ht
  refine ht.congr' ?_
  filter_upwards [Cartesian.eventually_injective hi hu hv huv] with s hs
  rw [← Cartesian.pair_kernel hc i l hs]
  field_simp

/-- The lowest magnetic contribution uses only the prescribed
conformal magnetic limit of the free lattice state. -/
theorem magnetic_of_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Magnetic K Δ := by
  obtain ⟨w, d, hc⟩ := Charge.exists_channel hν hS h
  exact hc.magnetic h.primary (fun l y hy => (h.analytic _ l y hy).continuousAt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion
end
