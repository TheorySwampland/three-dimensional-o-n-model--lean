module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Numerator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Counter
public import Mathlib.Analysis.Normed.Operator.Mul


/-! A contact calculation retains the output diagram on the
variable side. A calculation at infinity retains a functional on the
input diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


open scoped Classical

variable [CompleteSpace E] {x d : ℕ → E} {v : ι → ℕ → E} {H : Submodule ℝ (E →L[ℝ] ℝ)}

def partialSum (x : ℕ → E) (n : ℕ) := ∑ i ∈ Finset.range n, x i

omit [CompleteSpace E] in
theorem ordinary_of_partialSum {L : E →L[ℝ] ℝ}
    (h : Tendsto (fun n => L (partialSum x n)) atTop (𝓝 s)) :
    ordinary (fun n => L (x n)) s := by
  simpa only [ordinary,partialSum,map_sum] using h

theorem inside (hA : ∀ i j, fast (A i j)) (hu : ∀ i, fast (u i))
    (hv : ∀ i, fast (v i)) (hd : fast d)
    (h : ∀ L ∈ H, solves A u (fun i n => L (v i n)) (fun n => L (d n)) (fun n => L (x n))) :
    ∃ y, represents H (partialSum x) y := by
  obtain ⟨y,hy⟩ := represent (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip hA hv hu hd
  refine ⟨y,fun L hL b hb =>
    hy L L (ContinuousLinearMap.id ℝ ℝ) ?_ _ _ (ordinary_of_partialSum hb) (h L hL)⟩
  intro a b
  change L (b • a) = L a * b
  rw [map_smul,smul_eq_mul,mul_comm]

theorem outside (hA : ∀ i j, fast (A i j)) (hu : ∀ i, fast (u i))
    (hv : ∀ i, fast (v i)) (hd : fast d)
    (h : ∀ L ∈ H, solves A (fun i n => L (v i n)) u (fun n => L (d n)) (fun n => L (x n))) :
    ∃ y, represents H (partialSum x) y := by
  obtain ⟨y,hy⟩ := represent (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) hA hu hv hd
  refine ⟨y,fun L hL b hb =>
    hy L (ContinuousLinearMap.id ℝ ℝ) L ?_ _ _ (ordinary_of_partialSum hb) (h L hL)⟩
  intro a b
  exact map_smul L a b

theorem contact {κ : Type} [Fintype κ] (q : κ → E) (z : ℕ → E)
    (hz : ∀ n, partialSum x n - z n ∈ Submodule.span ℝ (Set.range q))
    (hA : ∀ i j, fast (A i j)) (hu : ∀ i, fast (u i))
    (hv : ∀ i, fast (v i)) (hd : fast d)
    (h : ∀ L ∈ H, solves A u (fun i n => L (v i n)) (fun n => L (d n)) (fun n => L (x n))) :
    ∃ y, represents H z y := by
  obtain ⟨y,hy⟩ := inside hA hu hv hd h
  exact counter H (partialSum x) z q hz y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
