module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Support

/-! A bounded exterior test can accompany a signed local reading
and a second exterior factor. Only that second factor is measured
on the graph with the fourfold core deleted. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian Filter MeasureTheory Set StatisticalMechanics Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Hole)

structure Outside (q : Hole) (H : Observable) (M : ℝ) : Prop where
  bounded : IsBoundedObservable H
  price : ∀ σ, |H σ| ≤ M
  clear : ∃ S : Finset Site, DependsOn H (S : Set Site) ∧ Disjoint S q.guard

variable {F : Frame} {f g : Point 2 → ℝ} {u C M A : ℝ}
    {q p : Hole} {H X : Observable} {S : Finset Site}

theorem Outside.one (q : Hole) : Outside q 1 1 :=
  ⟨.of_continuous continuous_const,fun _ => abs_one.le,∅,fun _ _ _ => rfl,
    by simp⟩

theorem Outside.mono (h : Outside q H M) (hp : p.guard ⊆ q.guard) : Outside p H M := by
  obtain ⟨D,hd,he⟩ := h.clear
  exact ⟨h.bounded,h.price,D,hd,Disjoint.mono_right hp he⟩

theorem Outside.nonneg (h : Outside q H M) : 0 ≤ M :=
  (abs_nonneg _).trans (h.price (exterior 0))

namespace Frame

theorem read_guard (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ g) (he : g ≤ f)
    (hc : Price.Rate C) (q : Hole) (hw : ∀ x ∈ q.guard, F.site g x = 0)
    (hh : IsBoundedObservable H) (hs : DependsOn H (S : Set Site)) (hd : Disjoint S q.guard)
    (hm : ∀ᶠ n in atTop, Price.mean (box n \ q.core) (F.site g) (fun σ => |H σ|) ≤ M) :
    |F.read f g (q.value * H)| ≤ C * q.charge * M := by
  have hp : Price.Packing (S ∪ q.guard) S (fun _ : Unit => q) {()} :=
    ⟨Finset.subset_union_left,fun _ _ => Finset.subset_union_right,fun _ _ => hd,
      fun _ _ _ _ e => (e (Subsingleton.elim ..)).elim⟩
  have hz : ∀ x ∈ S ∪ q.guard, x ∉ S → F.site g x = 0 :=
    fun x hx hs => hw x ((Finset.mem_union.mp hx).resolve_left hs)
  have he' := read_joint hν hρ hf hg h he hc hp hz hh hs
    (M := M) (by simpa [Price.remaining] using hm)
  have hx : Price.bundle (fun _ : Unit => q) {()} H = q.value * H := by
    funext σ
    simp [Price.bundle]
  simpa only [hx,Finset.prod_singleton] using he'

theorem read_guard_mul (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ g) (he : g ≤ f)
    (hc : Price.Rate C) (q : Hole) (hw : ∀ x ∈ q.guard, F.site g x = 0)
    (ho : Outside q H M) (hx : IsBoundedObservable X) (hs : DependsOn X (S : Set Site))
    (hd : Disjoint S q.guard)
    (hm : ∀ᶠ n in atTop, Price.mean (box n \ q.core) (F.site g) (fun σ => |X σ|) ≤ A) :
    |F.read f g (q.value * H * X)| ≤ C * q.charge * (M * A) := by
  obtain ⟨T,ht,he'⟩ := ho.clear
  have h₁ : DependsOn (H * X) (↑(T ∪ S) : Set Site) := fun _ _ e =>
    congrArg₂ (· * ·) ((ht.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
      ((hs.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e)
  rw [mul_assoc q.value]
  refine read_guard hν hρ hf hg h he hc q hw (ho.bounded.mul hx) h₁
    (Finset.disjoint_union_left.mpr ⟨he',hd⟩) ?_
  filter_upwards [hm] with n hn
  refine (Price.mean_mono _ _ (ho.bounded.mul hx).abs (hx.abs.smul M) ?_).trans ?_
  · intro σ
    change |H σ * X σ| ≤ M * |X σ|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ho.price σ) (abs_nonneg _)
  rw [Price.mean_smul]
  exact mul_le_mul_of_nonneg_left hn ho.nonneg

theorem Fits.terminal (h : F.Fits q u) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hu : 0 < u) {B : ℝ} (hf : PositiveSource f B)
    (hc : Price.Rate C) (ho : Outside q H M) :
    |F.read f (F.blank u q.x f) (q.value * H)| ≤ C * q.charge * M := by
  obtain ⟨S,hs,hd⟩ := ho.clear
  have hg := hf.blank F u q.x
  exact read_guard hν hρ hf.toCompactSource hg.toCompactSource hg.nonneg (blank_le hf.nonneg F u q.x)
    hc q (h.blank_zero hρ hu) ho.bounded hs hd (.of_forall fun _ =>
      Price.mean_abs_le _ _ ho.bounded ho.price)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
