module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Information

/-!
# Exterior information increment for a cube

The conditional entropy difference for removing the observed box
controls the change of the wall information. Each new face is a
prefix of a strip whose first r layers avoid the observed box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r k N : ℕ} {A : ℝ}

/-- Effect of adding the first k layers of an oriented strip. -/
theorem face (hν : IsFreeBoundaryState betaChi ν) (d : Strip r)
    (hk : 1 ≤ k) (hr : 8*k ≤ r) (hN : 3*r ≤ N) (hd : Disjoint (d.D r) (box r))
    (ha : let L := r / 3
          price ν (d.D L) (d.D (L+L)) (d.D (L+(k+N))) ≤ A) :
    let V := d.D (k+N)
    let U := V \ d.D k
    E ν (U \ box r) - E ν U ≤ E ν (V \ box r) - E ν V + 4 * A * k / r := by
  intro V U
  have hsub : d.D r ⊆ V \ box r := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨d.mono (show r ≤ k+N by omega) hx, Finset.disjoint_left.mp hd hx⟩
  have h := increment_mono hν (d.mono (show k ≤ r by omega)) hsub
  have htail := d.tail hν k (r-k)
  rw [show k + (r-k) = r by omega] at htail
  have hm : (V \ box r) \ d.D k = U \ box r := sdiff_sdiff_comm
  rw [htail, hm] at h
  have hu : E ν U = E ν (d.D N) := d.tail hν k N
  have hp : (E ν V - E ν (d.D N)) - (E ν (d.D r) - E ν (d.D (r-k))) ≤
      4 * A * k / r := by
    refine (d.short hν hk hr hN).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num)) (Nat.cast_nonneg k)) (Nat.cast_nonneg r)
  linarith only [h, hu, hp]

theorem cube (hν : IsFreeBoundaryState betaChi ν) (hk : 1 ≤ k) (hr : 8*k ≤ r)
    (ha : ∀ (d : Strip r) (T : ℕ), 3*r ≤ T → T ≤ 6*r →
      let L := r / 3
      price ν (d.D L) (d.D (L+L)) (d.D (L+T)) ≤ A) :
    info r (2*r) ν ≤ info r (2*r+k) ν + ENNReal.ofReal (24 * A * k / r) := by
  obtain ⟨U, hzero, hsix, hstep⟩ := faces hk hr
  let f := fun i => E ν (U i \ box r) - E ν (U i)
  have hs (i : ℕ) (hi : i < 6) : f i ≤ f (i+1) + 4 * A * k / r := by
    obtain ⟨d, n, hn, hn', h₁, h₂, hd⟩ := hstep i hi
    unfold f
    rw [h₁, h₂]
    exact face hν d hk hr hn hd (ha d (k+n) (by omega) (by omega))
  have ht (i : ℕ) (hi : i ≤ 6) : f 0 ≤ f i + i * (4 * A * k / r) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih (by omega), hs i hi]
  have hv := ht 6 (by decide)
  unfold f at hv
  rw [hzero, hsix] at hv
  rw [info_eq hν (show r < 2*r by omega), info_eq hν (show r < 2*r+k by omega)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [show 24 * A * k / r = ((6 : ℕ) : ℝ) * (4 * A * k / r) by push_cast; ring]
  linarith only [hv]

/-- Uniform exterior information increment under the separated-end bound. -/
theorem bound (hν : IsFreeBoundaryState betaChi ν) (hb : StripBudget ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → 8*k ≤ r →
      info r (2*r) ν ≤ info r (2*r+k) ν + ENNReal.ofReal (C * k / r) := by
  obtain ⟨A, ha, h⟩ := hb
  refine ⟨24 * A, by positivity, ?_⟩
  filter_upwards [h] with r hr
  exact fun _ hk hkr => cube hν hk hkr hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
