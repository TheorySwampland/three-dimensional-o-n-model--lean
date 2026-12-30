module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Family

/-! Reading an exhaustive family of outcomes on a commuting factor.
The sum of the weighted gains is taken on the actual output vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event

open Mix
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P Q R : VonNeumannAlgebra H} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Y : ι → H →L[ℂ] H} {Z : κ → H →L[ℂ] H}

theorem project (hm : ∀ i, Y i ∈ P.commutant) (hs : ∑ i, star (Y i) * Y i = 1) (x : H) :
    Resolves P x (fun i => Y i x) := by
  intro a ha
  have he (i : ι) : expect (Y i x) a = expect x (star (Y i) * Y i * a) := by
    have hc : a * Y i = Y i * a := VonNeumannAlgebra.mem_commutant_iff.mp (hm i) _ ha
    rw [mul_assoc,← hc,expect_star_mul,mul_apply_eq_comp,expect_apply]
  simp only [he,← map_sum,← Finset.sum_mul,hs,one_mul]

theorem record_project (hf : Factor F) (hq : Apart F Q) (hr : Apart F R) (hpr : P ≤ R)
    (hy : ∀ i, Y i ∈ R) (hm : ∀ i, Y i ∈ Q.commutant)
    (hs : ∑ i, star (Y i) * Y i = 1) (x : H) :
    gain F P Q x ≤ gain F P R x + ∑ i, gain F P Q (Y i x) := by
  refine record (u := fun i => Y i x) hf hq hr hpr (project ?_ hs x) (project ?_ hs x)
  · intro i
    rw [commutant_join]
    exact ⟨hr.symm (hy i),hm i⟩
  intro i
  rw [commutant_join,cap,VonNeumannAlgebra.commutant_commutant]
  exact ⟨hr.symm (hy i),le_join_left _ _ (hy i)⟩

theorem two_project [Nontrivial H] (hf : Factor F) (hp : Factor P) (hd : Apart F P)
    (hy : ∀ i, Y i ∈ (join F P).commutant) (hz : ∀ j, Z j ∈ P.commutant)
    (hc : ∀ i j, Y i * Z j = Z j * Y i)
    (hs : ∑ i, star (Y i) * Y i = 1) (ht : ∑ j, star (Z j) * Z j = 1) (x : H) :
    value F P x ≤ classicalInfo x (fun i => Y i x) (fun j => Z j x)
      (fun i j => Z j (Y i x)) + 2 * ∑ i, entropy F (Y i x) + ∑ j, entropy P (Z j x) := by
  refine two_readings hf hp hd (project hy hs x) (project hz ht x)
    (fun i => project hz ht (Y i x)) (fun j => ?_)
  have he (i : ι) : Z j (Y i x) = Y i (Z j x) := by
    rw [← mul_apply_eq_comp,← hc,mul_apply_eq_comp]
  simp only [he]
  exact project (fun i => anti (le_join_right F P) (hy i)) hs (Z j x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event
