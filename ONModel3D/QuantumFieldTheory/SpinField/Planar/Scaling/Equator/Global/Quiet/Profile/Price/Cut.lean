module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Restore

/-! The uniform price of a family of signed local readings is
measured on the free graph with all their cores removed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open Stress.Fixed

variable {ι : Type} {I S : Finset Site} {a : Site → ℝ} {C M : ℝ}
    {H : Observable} {b : ι → Hole} {s : Finset ι}

theorem Packing.paid (h : Packing I S b s) (hc : Rate C)
    (ha : 0 ≤ a) (hw : ∀ x ∈ I, x ∉ S → a x = 0)
    (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site))
    (hm : ∀ D, I ⊆ D → mean (remaining D b s) a (fun σ => |H σ|) ≤ M) :
    Paid I a (bundle b s H) ((∏ i ∈ s, C * (b i).charge) * M) :=
  ⟨fun hi hd => (h.charge hc hi hd ha hw hH hs).mono
    (mul_le_mul_of_nonneg_left (hm _ hi) (hc.price_nonneg ..))⟩

theorem Rate.paid (hc : Rate C) (q : Hole) (hi : q.guard ⊆ I)
    (ha : 0 ≤ a) (hw : ∀ x ∈ q.guard, a x = 0)
    (hH : IsBoundedObservable H) (hs : DependsOn H (↑(I \ q.guard) : Set Site))
    (hm : ∀ D, I ⊆ D → mean (D \ q.core) a (fun σ => |H σ|) ≤ M) :
    Paid I a (q.value * H) (C * q.charge * M) := by
  have hp : Packing I (I \ q.guard) (fun _ : Unit => q) {()} :=
    ⟨Finset.sdiff_subset,fun _ _ => hi,
      fun _ _ => Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2,
      fun _ _ _ _ e => (e (Subsingleton.elim ..)).elim⟩
  have hz : ∀ x ∈ I, x ∉ I \ q.guard → a x = 0 :=
    fun x hx hn => hw x (Classical.byContradiction fun ho => hn (Finset.mem_sdiff.mpr ⟨hx,ho⟩))
  have he : bundle (fun _ : Unit => q) {()} H = q.value * H := by
    funext σ
    simp [bundle]
  simpa only [he,Finset.prod_singleton] using hp.paid hc ha hz hH hs
    (M := M) (by simpa [remaining] using hm)

theorem Rate.alone (hc : Rate C) (q : Hole) (hi : q.guard ⊆ I)
    (ha : 0 ≤ a) (hw : ∀ x ∈ q.guard, a x = 0) :
    Paid I a q.value (C*q.charge) := by
  have hb : IsBoundedObservable (1 : Observable) := .of_continuous continuous_const
  simpa only [mul_one] using hc.paid q hi ha hw hb (fun _ _ _ => rfl)
    (M := 1) (fun _ _ => mean_abs_le _ _ hb fun _ => abs_one.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
