module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Affine

/-! Successive affine corrections preserve the lower-order equations.
The same finite order that detects the force ideal now gives a
convergent representative of the prescribed formal observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open Selection.Valuation Selection.Projection Selection.Terminal
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι α : Type} [Fintype ι] {F : ι → Formal ι}
    {p : Formal ι} {n : ℕ} {T : Observation ι α} {z : α}

private theorem step (ht : ∀ n, Transverse F n) (hp : Represented F n p)
    (hl : ∀ j < n, p ∈ test F j) :
    ∃ q : convergent ι, p - inclusion ι q ∈ through F n := by
  classical
  let J := ⨅ j < n, test F j
  have he : (J.comap (inclusion ι)).map (inclusion ι) = J := by
    unfold J
    cases n with
    | zero => simp [Ideal.map_top]
    | succ n =>
      simp only [Nat.lt_succ_iff]
      exact through_extension fun j _ => ht j
  have hm : p ∈ (J.comap (inclusion ι)).map (inclusion ι) := by
    rw [he]
    exact Ideal.mem_iInf.mpr fun j => Ideal.mem_iInf.mpr (hl j)
  obtain ⟨s,hs,a,ha⟩ :=
    (Submodule.mem_span_image_iff_exists_fun (Formal ι) (v := inclusion ι)
      (s := (J.comap (inclusion ι) : Set (convergent ι)))).mp hm
  apply affine (ht n) hp hl (fun i : s => i.val) _ a ha
  intro i j hj
  have hi : inclusion ι i.val ∈ J := hs i.property
  exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hi j) hj

theorem through_order (ht : ∀ n, Transverse F n) (hp : ∀ n, Represented F n p) (n : ℕ) :
    ∃ q : convergent ι, p - inclusion ι q ∈ through F n := by
  induction n with
  | zero => exact step ht (hp 0) (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    have hl (j) (hj : j < n+1) : p - inclusion ι q ∈ test F j :=
      Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hq j) (Nat.le_of_lt_succ hj)
    obtain ⟨r,hr⟩ := step ht ((hp _).sub (represented_of_conv q.property)) hl
    exact ⟨q+r,by rw [map_add,← sub_sub]; exact hr⟩

theorem descent (ht : AnalyticProbe F) (hp : ∀ n, Represented F n p) :
    ∃ q : convergent ι, p - inclusion ι q ∈ forceIdeal F := by
  obtain ⟨N,hN⟩ := finite_order F
  rw [← hN N le_rfl]
  exact through_order ht.transverse hp N

theorem Agrees.descent (h : Agrees F T z p) (ht : AnalyticProbe F) (hs : T.AnalyticTrace F) :
    ∃ q : convergent ι, p - inclusion ι q ∈ forceIdeal F :=
  Extension.descent ht (h.represented hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
