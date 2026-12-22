module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Tail

/-! Index the transverse square by integer pairs. Each nonzero displacement has one tangent coordinate realizing its maximum absolute size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open QFTInfra.LatticeMaximalCorrelation.Normal (axis diag)
open Filter
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : QFTInfra.LatticeMaximalCorrelation.Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

abbrev Index := ℕ × ℕ

def offset (p q : Index) : Plane := ![(q.1:ℤ)-p.1,(q.2:ℤ)-p.2]
def span (a : Plane) := max (a 0).natAbs (a 1).natAbs

def step (l : ℕ) (j : Fin 3) : Site := (8*l) • (axis j).v
def grid (l : ℕ) (j k : Fin 3) (p : Index) := p.1 • step l j + p.2 • step l k

theorem offset_inj (p : Index) : Function.Injective (offset p) := by
  intro q r h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [offset] at h₀ h₁
  exact Prod.ext h₀ h₁

theorem span_eq (a : Plane) : (span a:ℝ) = ‖a‖ := by
  simp [span,EisensteinSeries.norm_eq_max_natAbs]

theorem span_pos {a : Plane} (ha : a ≠ 0) : 0 < span a :=
  (Nat.cast_pos (α := ℝ)).mp ((span_eq a).symm ▸ norm_pos_iff.mpr ha : (0:ℝ) < span a)

theorem step_zero (l : ℕ) (hij : i ≠ j) : (axis i).ht (step l j) = 0 := by
  simp [step,hij]

theorem grid_zero (l : ℕ) (hij : i ≠ j) (hik : i ≠ k) (p : Index) :
    (axis i).ht (grid l j k p) = 0 := by
  rw [grid,map_add,map_nsmul,map_nsmul,step_zero l hij,step_zero l hik,smul_zero,smul_zero,add_zero]

theorem grid_distance (l : ℕ) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (p q : Index) :
    ∃ b : Fin 3, b ≠ i ∧
      |(grid l j k q - grid l j k p) b| = (↑(8*l*span (offset p q):ℕ):ℤ) := by
  have aux (a b : ℕ) :
      |(a:ℤ)*(8*l) - b*(8*l)| = (↑(8*l*((a:ℤ)-b).natAbs:ℕ):ℤ) := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 8*l),
      Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← Int.abs_eq_natAbs,mul_comm]
  rcases le_total ((offset p q) 0).natAbs ((offset p q) 1).natAbs with h|h
  · refine ⟨k,hik.symm,?_⟩
    rw [span,max_eq_right h]
    simpa [grid,step,offset,hjk,hjk.symm] using aux q.2 p.2
  refine ⟨j,hij.symm,?_⟩
  rw [span,max_eq_left h]
  simpa [grid,step,offset,hjk,hjk.symm] using aux q.1 p.1

def square (N : ℕ) := Finset.range N ×ˢ Finset.range N

theorem square_size (N : ℕ) : (square N).card = N^2 := by simp [square,sq]

theorem Rate.row (hc : Rate μ X l M) (h : Family μ r X)
    (hr : 2*r ≤ l) (hl : 0 < l) (hm : 0 ≤ M) (hn : 0 ≤ C) (hnear : Cap μ X l C)
    {A ε : ℝ} (hs : SmallTail A ε) (hF : X 0 F) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (N : ℕ) (p : Index) :
    (∑ q ∈ square N, gamma μ F i l (grid l j k q - grid l j k p)) ≤ A*C + ε*M := by
  have he (q : Index) : (axis i).ht (grid l j k q - grid l j k p) = 0 := by
    rw [map_sub,grid_zero l hij hik,grid_zero l hij hik,sub_zero]
  refine hs C M hn hm _ (square N) _ (offset_inj p) _
    (fun q => hnear.gamma_le h hr hn hF (he q)) ?_
  intro q hq
  obtain ⟨b,hb,hg⟩ := grid_distance l hij hik hjk p q
  refine (hc.far h hr hl hm hF (he q) hb (span_pos hq) hg).trans_eq ?_
  rw [tail,Real.rpow_neg (norm_nonneg _),Real.rpow_ofNat,span_eq,div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
