module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fair

/-! The fair counting kernels retain precisely the finite index set of
points or cuts. Extract each jet before summing these finite readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open MeasureTheory Finset

variable {κ J P : Type} [CommRing J] [Algebra ℝ J] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

local notation "R₀" => Separated.Quotient D M

theorem count_form (S : F.Quantity o (P × ℕ)) {c : Weight P}
    (hc : S.weight = c.pull Prod.fst measurable_fst)
    {g : P × ℕ → ℝ} {A : P → ℝ} (hg : Measurable g)
    (hA : Measurable A) (ha : ∀ p, 0 < A p)
    (p : P) (hf : Fair Measure.count g A 1 p)
    (s : Finset ℕ) (hs : ∀ n, g (p,n) = if n ∈ s then 1 else 0) (W : Family → ℝ) :
    (S.average Measure.count c hc hg hA ha zero_le_one).form W p =
      ∑ n : s, S.form W (p,n.val) := by
  rw [Symbol.average_form S c hc hg hA ha zero_le_one W hf]
  have ht : HasSum (fun n => g (p,n) * S.form W (p,n))
      (∑ n ∈ s, g (p,n) * S.form W (p,n)) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by rw [hs,ite_eq_right hn,zero_mul])
  rw [count_series ht]
  refine Eq.trans (sum_congr rfl (g := fun n => S.form W (p,n))
    (fun n hn => by rw [hs,ite_eq_left hn,one_mul])) ?_
  exact (s.sum_attach (fun n => S.form W (p,n))).symm

theorem count_result (E : F.Quantity o (P × Fin r))
    (s : Finset ℕ) (g : ℕ → Fin r → (Fin r → ℝ) → ℝ)
    (hg : ∀ n ∈ s, ∀ i, AnalyticAt ℝ (g n i) 0) (p : P)
    (he : ∀ i z, scalar o u x E (p,i) z = ∑ n : s, g n.val i z) :
    result D M π T u x E p = ∑ n : s, row (R := R₀) π T
      (fun i => sample D M (g n.val i)) := by
  have h (i) : read o u x D M E (p,i) = ∑ n : s, sample D M (g n.val i) := by
    rw [read,funext (he i)]
    exact sample_sum D M (g := fun n : s => g n.val i) (fun n => hg _ n.property i)
  simp only [result,row,h,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
