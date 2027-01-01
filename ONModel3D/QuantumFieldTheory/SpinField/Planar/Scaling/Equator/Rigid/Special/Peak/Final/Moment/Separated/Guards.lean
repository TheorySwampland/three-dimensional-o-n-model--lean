module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cut two disjoint holes at the same time. The added annular field avoids both prediction guards, so its price on the remaining reference graph is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}

def Vacant (F : Frame) (f : Point 2 → ℝ) (b : Hole) :=
  ∀ x, f x ≠ 0 → ∀ i ∈ b.guard, F.ρ + exp (-F.t) < dist (F.position i) x

theorem vacant_blank {b : Hole} (ht : F.Fits b u) (hu : 0 < u)
    (hv : f ≤ F.blank u b.x g) (hf : 0 ≤ f) : Vacant F f b := by
  intro x hx i hi
  by_contra! h
  have he : ‖x - F.position b.x‖ ≤ u := by
    rw [← dist_eq_norm]
    linarith only [ht.close hi,h,dist_triangle_left x (F.position b.x) (F.position i)]
  apply hx
  refine le_antisymm ((hv x).trans ?_) (hf x)
  rw [Frame.blank,Pi.sub_apply,Frame.removed,Insertion.cut_one hu he,mul_one,sub_self]

variable {b : Fin 2 → Hole}

theorem guarded {a : Site → ℝ} (hc : Price.Rate D) (ha : 0 ≤ a)
    (hd : Pairwise (fun i t => Disjoint (b i).guard (b t).guard))
    (hw : ∀ i, ∀ x ∈ (b i).guard, a x = 0)
    (hx : IsBoundedObservable X) {S : Finset Site} (hs : DependsOn X (↑S : Set Site))
    (ht : ∀ i, Disjoint S (b i).guard)
    (hm : ∀ I, S ⊆ I → Price.mean I a (fun σ => |X σ|) ≤ M) :
    ∃ I : Finset Site, Paid I a (Price.bundle b Finset.univ X)
      ((∏ i, D*(b i).charge)*M) := by
  let I := S ∪ Finset.univ.biUnion (fun i => (b i).guard)
  have hp : Price.Packing I S b Finset.univ :=
    ⟨Finset.subset_union_left,fun i _ _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩),fun i _ => ht i,fun i _ k _ => hd (i := i) (j := k)⟩
  refine ⟨I,hp.paid hc ha ?_ hx hs (fun Ω hΩ => hm _ (Finset.subset_union_left.trans (hp.extend hΩ).subset))⟩
  intro x hi hn
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hi).resolve_left hn)
  exact hw i _ hi

theorem Sparse.guard (h : Sparse F j A B C f) (hc : Price.Rate D)
    (hd : Pairwise (fun i t => Disjoint (b i).guard (b t).guard))
    (hv : ∀ i, Vacant F f (b i)) (hu : A ≤ u) (hw : v ∈ Icc u (2*u)) :
    ∃ I : Finset Site, Paid I (F.site (F.removed u j f)) (Price.bundle b Finset.univ (extra F j f u v))
      ((∏ i, D*(b i).charge)*(C*A*u^(-5/4:ℝ))) := by
  have hu' := (zero_lt_one.trans_le h.amp).trans_le hu
  have hg := h.source.band F j hu' hw.1
  obtain ⟨I,hi⟩ := F.covers_compact hg.compact
  let S := I \ Finset.univ.biUnion (fun i => (b i).guard)
  have hs : F.CoversField (F.band u v j f) S := by
    intro x hx t ht
    have h₀ : f x ≠ 0 := (lt_of_lt_of_le (lt_of_le_of_ne (hg.nonneg x) (Ne.symm hx))
      (Band.upper h.source F j u v x)).ne'
    refine Finset.mem_sdiff.mpr ⟨hi x hx t ht,fun he => ?_⟩
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    exact ht.not_gt (hv i x h₀ t he)
  refine guarded hc (Frame.site_nonneg h.smooth.1 (h.source.removed F u j).nonneg)
    hd ?_ ((Frame.covered_weight h.smooth.1 hg.toCompactSource).sub
      (.of_continuous continuous_const)) (S := S) ?_ ?_
    (fun Ω hΩ => h.patch hu hw Ω (hs.mono hΩ))
  · intro i t ht
    refine Frame.site_eq_zero h.smooth.1 (fun y hy => ?_)
    have h₀ : f y = 0 := Classical.byContradiction fun he => hy.not_gt (hv i y he t ht)
    rw [Frame.removed,h₀,zero_mul]
  · exact fun _ _ e => congrArg (fun x => x-1) (hs.weight_support h.smooth.1 hg.integrable e)
  intro i
  exact Finset.disjoint_left.mpr fun _ hx he =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
