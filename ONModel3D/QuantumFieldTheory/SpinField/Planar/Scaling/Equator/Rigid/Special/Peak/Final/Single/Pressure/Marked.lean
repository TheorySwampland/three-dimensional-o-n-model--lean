module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the single-hole estimate to each exponential test after removing the source on the guard. The remaining point and direction may overlap each other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}



namespace Pressure

theorem raw_bound (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hf : PositiveSource f B)
    (hp : Paid I (F.site f) X M) :
    |Source.Expansion.raw F f X| ≤ M*F.mass f := by
  have hm := zero_lt_one.trans_le (Frame.mass_one hν hρ hf.toCompactSource hf.nonneg)
  have he := Frame.paid_mean hν hρ hf.toCompactSource hf.nonneg hp
  change |Source.Expansion.raw F f X / F.mass f| ≤ M at he
  rwa [abs_div,abs_of_pos hm,div_le_iff₀ hm] at he

theorem mark_support {J : Finset Site} (hρ : 0 < F.ρ)
    (hg : Small g) (hi : F.CoversField g J) (hx : DependsOn X (J : Set Site))
    (t : ℝ) (h : ℝ → ℝ) :
    DependsOn (mark X (F.field g) t h) (J : Set Site) := by
  intro σ τ he
  unfold mark
  rw [hx he,hi.field_support hρ hg.1.toCompactSource he]

theorem simple (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hc : Ratio F B C) (hf : PositiveSource f B)
    (hg : Small g) (hx : Power F B I X 2 M) :
    Source.Expansion.Test F f g X ((M+C)*F.mass f) := by
  intro t ht w hw hb
  obtain ⟨J,hJ⟩ := F.covers_compact hg.1.compact
  have hj : F.CoversField g (I ∪ J) := hJ.mono Finset.subset_union_right
  have hp : Paid (I ∪ J) (F.site f) (mark X (F.field g) t w) (M+C) :=
    Paid.direct (mark_bounded hx.bounded (hc hf hg hJ).bounded hw hb t)
      (mark_support hρ hg hj
        (hx.support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) _ _)
      (fun _ hd => mark_mean hc hf hg hx ht.le hw hb
        (Finset.subset_union_left.trans hd) (hj.mono hd))
  refine le_trans (le_of_eq (congrArg abs ?_)) (raw_bound hν hρ hf hp)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.mul_apply,Function.comp_apply,mark,Source.Expansion.weight hρ
    hf.toCompactSource hg.1.toCompactSource]
  ring

theorem guarded (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hc : Ratio F B C) (hf : PositiveSource f B)
    (hg : Small g) (hx : Power F B I X 2 M) (hr : Price.Rate A)
    {b : Hole} (ha : Source.Expansion.Avoids F f g b) (hd : Disjoint I b.guard) :
    Source.Expansion.Test F f g (b.value*X) (A*b.charge*(M+C)*F.mass f) := by
  intro t ht w hw hb
  obtain ⟨J,hJ⟩ := F.covers_compact hg.1.compact
  let K := I ∪ J ∪ b.guard
  have hj : F.CoversField g (K \ b.guard) := by
    intro y hy z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      (hJ _ hy _ hz)),fun he => hy (ha z he y hz).2⟩
  have hi : I ⊆ K \ b.guard := fun _ he => Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ he),Finset.disjoint_left.mp hd he⟩
  have hp : Paid K (F.site f) (b.value*mark X (F.field g) t w) (A*b.charge*(M+C)) := by
    refine hr.paid b Finset.subset_union_right (Frame.site_nonneg hρ hf.nonneg)
      (fun z hz => Frame.site_eq_zero hρ fun y hy => (ha z hz y hy).1)
      (mark_bounded hx.bounded (hc hf hg hJ).bounded hw hb t)
      (mark_support hρ hg hj (hx.support.mono (Finset.coe_subset.mpr hi)) _ _) ?_
    intro D hD
    have he := Finset.sdiff_subset_sdiff hD b.core_subset
    exact mark_mean hc hf hg hx ht.le hw hb (hi.trans he) (hj.mono he)
  refine le_trans (le_of_eq (congrArg abs ?_)) (raw_bound hν hρ hf hp)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.mul_apply,Function.comp_apply,mark,Source.Expansion.weight hρ
    hf.toCompactSource hg.1.toCompactSource]
  ring

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
