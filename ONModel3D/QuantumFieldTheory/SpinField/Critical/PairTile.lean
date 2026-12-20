module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairPolynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactCorrelation

/-! Partition a weighted pair polynomial by the first site. The second
site lies in the enlarged tile whenever the coefficient is nonzero.
No regularity of the coefficient on the lattice is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n m r : ℕ}
  {w : (Fin 2 → Site) → ℂ} {D : ℝ}

def tilePair (ν : ProbabilityMeasure (SpinConfiguration N)) (n m : ℕ)
    (w : (Fin 2 → Site) → ℂ) (u : Site) (z : Fin 2 → Site) : ℂ :=
  if contactTile m (z 0) = u then (amplitude ν n : ℂ)^2 * w z else 0

theorem tilePair_sum (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ)
    (hm : 0 < m) (S : Finset Site) (l : Fin 2 → Fin N)
    (hz : ∀ z, w z ≠ 0 → ‖z 0‖ ≤ (m:ℝ)*r) :
    spinPolynomial S l (fun z => (amplitude ν n : ℂ)^2 * w z) =
      (fun σ => ∑ u ∈ box (r+1), spinPolynomial S l (tilePair ν n m w u) σ) := by
  funext σ
  simp only [spinPolynomial]
  rw [Finset.sum_comm (s := box (r+1))]
  refine Finset.sum_congr rfl fun z _ => ?_
  let y (i : Fin 2) := (z i).val
  rw [← Finset.mul_sum]
  by_cases h : w y = 0
  · simp [tilePair,show (fun i => (z i).val) = y from rfl,h]
  have hu : contactTile m (z 0).val ∈ box (r+1) := contactTile_mem hm (hz y h)
  simp [tilePair,hu]

theorem tilePair_near (hm : 0 < m) (hw : ∀ z, w z ≠ 0 → dist (z 1) (z 0) ≤ (m:ℝ))
    {u : Site} {z : Fin 2 → Site} (h : tilePair ν n m w u z ≠ 0) (i : Fin 2) :
    dist (z i) (m • u) ≤ 2 * (m:ℝ) := by
  have ht : contactTile m (z 0) = u := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hz : w z ≠ 0 := by
    intro he
    simp [tilePair,he] at h
  have h0 := contactTile_near hm (z 0)
  rw [ht] at h0
  fin_cases i
  · exact h0.trans (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · exact (dist_triangle _ (z 0) _).trans ((add_le_add (hw z hz) h0).trans_eq (by ring))

theorem tilePair_depends (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ)
    (hm : 0 < m) (hw : ∀ z, w z ≠ 0 → dist (z 1) (z 0) ≤ (m:ℝ)) (S : Finset Site)
    (l : Fin 2 → Fin N) (u : Site) :
    DependsOn (spinPolynomial S l (tilePair ν n m w u)) (Metric.closedBall (m • u) ((2*m:ℕ):ℝ)) := by
  intro σ τ h
  refine Finset.sum_congr rfl fun z _ => ?_
  let y (i : Fin 2) := (z i).val
  by_cases hz : tilePair ν n m w u y = 0
  · simp only [show (fun i => (z i).val) = y from rfl,hz,mul_zero]
  have he (i) : σ (z i).val = τ (z i).val :=
    h _ (Metric.mem_closedBall.mpr (by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact tilePair_near hm hw hz i))
  simp only [he]

theorem tilePair_meanSquare (hr : IsReflectionPositiveState ν.toMeasure)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (hs : IsSpinSymmetric ν)
    (hm : 0 < m) (hn : 4*m ≤ n) (hw : ∀ z, w z ≠ 0 → dist (z 1) (z 0) ≤ (m:ℝ))
    (hD : 0 ≤ D) (hb : ∀ z, ‖w z‖ ≤ D) (S : Finset Site) (l : Fin 2 → Fin N) (u : Site) :
    meanSquare ν (spinPolynomial S l (tilePair ν n m w u)) ≤
      D^2 * (fourthConstant * ((5*(m:ℝ)/n)^3)^2) := by
  let c (x : Site) := if dist x (m • u) ≤ 2 * (m:ℝ) then amplitude ν n else 0
  have ha := amplitude_pos hp.twoPoint_nonneg (by omega : 0 < n)
  have hc (x) : 0 ≤ c x := by unfold c; split <;> positivity
  refine he.pairPolynomial_le hp hr.stationary hs S l _ c D ?_ hc (by positivity)
    (contactBlock_spinForm hp.twoPoint_nonneg hm hn (m • u) S)
  intro z
  by_cases hz : tilePair ν n m w u z = 0
  · rw [hz,norm_zero]
    exact mul_nonneg (mul_nonneg (hc _) (hc _)) hD
  have hl := tilePair_near hm hw hz
  simp only [c,ite_eq_left (hl 0),ite_eq_left (hl 1),← sq]
  unfold tilePair
  split
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hb z) (sq_nonneg _)
  · simp only [norm_zero]
    positivity

theorem readVariance_pair (hr : IsReflectionPositiveState ν.toMeasure)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (hs : IsSpinSymmetric ν)
    (hm : 0 < m) (hn : 4*m ≤ n) (hw : ∀ z, w z ≠ 0 → dist (z 1) (z 0) ≤ (m:ℝ))
    (hz : ∀ z, w z ≠ 0 → ‖z 0‖ ≤ (m:ℝ)*r) (hD : 0 ≤ D) (hb : ∀ z, ‖w z‖ ≤ D)
    (S : Finset Site) (l : Fin 2 → Fin N) :
    readVariance ν (spinPolynomial S l (fun z => (amplitude ν n : ℂ)^2 * w z)) ≤
      7200 * (D^2 * (fourthConstant * ((5*(m:ℝ)/n)^3)^2)) * (26 * (2*((r:ℝ)+1)+1)^5) := by
  rw [tilePair_sum ν n hm S l hz]
  simpa only [Nat.cast_add,Nat.cast_one] using
    readVariance_tiles hr hm (r+1) (fun u => spinPolynomial S l (tilePair ν n m w u))
      (fun _ => continuous_spinPolynomial _ _ _)
      (tilePair_meanSquare hr hp he hs hm hn hw hD hb S l)
      (tilePair_depends ν n hm hw S l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
