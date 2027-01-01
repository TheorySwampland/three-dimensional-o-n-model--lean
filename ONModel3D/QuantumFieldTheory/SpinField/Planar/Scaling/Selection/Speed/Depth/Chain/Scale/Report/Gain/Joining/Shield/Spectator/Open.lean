module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Plain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For the branch carrying the observation, propagate every exterior test back to one bounded multiplier on the unaltered magnetic sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

variable {I : Type} {f g v : I → Observable}

structure Opened (ν : ProbabilityMeasure Ω) (P : Set Site)
    (v f : I → Observable) (K : ℝ) : Prop where
  pos : 0 ≤ K
  raw : ∀ i, IsBoundedObservable (f i)
  localizes : ∀ i, DependsOn (f i) P
  dual : ∀ (Z : Observable) (M : ℝ), 0 ≤ M → Measurable Z → (∀ σ, |Z σ| ≤ M) →
    DependsOn Z Pᶜ → ∃ Y : Observable, Measurable Y ∧ (∀ σ, |Y σ| ≤ K*M) ∧
      ∀ i, (∫ σ, f i σ * Z σ ∂ν.toMeasure) = ∫ σ, v i σ * Y σ ∂ν.toMeasure

namespace Opened

theorem base (hf : ∀ i, IsBoundedObservable (v i)) (hs : ∀ i, DependsOn (v i) P) :
    Opened ν P v v 1 :=
  ⟨zero_le_one,hf,hs,fun Z M _ hz hb _ =>
    ⟨Z,hz,fun σ => (hb σ).trans_eq (one_mul M).symm,fun _ => rfl⟩⟩

theorem mono (h : Opened ν P v f K) (hp : P ⊆ Q) (hk : K ≤ L) : Opened ν Q v f L := by
  refine ⟨h.pos.trans hk,h.raw,fun i => (h.localizes i).mono hp,?_⟩
  intro Z M hm hz hb hs
  obtain ⟨Y,hy,he,hh⟩ := h.dual Z M hm hz hb (hs.mono (Set.compl_subset_compl.mpr hp))
  exact ⟨Y,hy,fun σ => (he σ).trans (mul_le_mul_of_nonneg_right hk hm),hh⟩

theorem translated (h : Opened ν P v f K) (hν : IsFreeBoundaryState betaChi ν) (u : Site) :
    Opened ν ((u + ·) '' P) v (fun i => f i ∘ StatisticalMechanics.shift u) K := by
  refine ⟨h.pos,fun i => (h.raw i).translate _,fun i _ _ e =>
    h.localizes i fun x hx => e _ ⟨x,hx,rfl⟩,?_⟩
  intro Z M hm hz hb hs
  let W := Z ∘ StatisticalMechanics.shift (-u)
  have hZ : IsBoundedObservable Z := ⟨hz,M,hb⟩
  have hw : IsBoundedObservable W := hZ.translate _
  have hl : DependsOn W Pᶜ := by
    intro σ τ e
    apply hs
    intro x hx
    exact e _ (fun hh => hx ⟨-u+x,hh,add_neg_cancel_left u x⟩)
  obtain ⟨Y,hy,he,hh⟩ := h.dual W M hm hw.1 (fun _ => hb _) hl
  exact ⟨Y,hy,he,fun i => (Construction.integral_translate_mul hν u (h.raw i) hZ).trans (hh i)⟩

theorem mul [Nonempty I] (h : Opened ν P v f K) (k : Plain ν Q g L) (hd : Disjoint P Q) :
    Opened ν (P ∪ Q) v (fun i => f i * g i) (K*L) := by
  have hL := k.bound
  obtain ⟨Y,hy,he⟩ := k
  refine ⟨mul_nonneg h.pos hL,fun i => (h.raw i).mul (he i).left,fun i _ _ e =>
    congrArg₂ (· * ·) ((h.localizes i).mono Set.subset_union_left e)
      ((he i).source.mono Set.subset_union_right e),?_⟩
  intro Z M hm hz hb hs
  have hZ : IsBoundedObservable Z := ⟨hz,M,hb⟩
  have hu := he (Classical.arbitrary I)
  have hl : DependsOn (Y*Z) Pᶜ := fun _ _ e => congrArg₂ (· * ·)
    (hu.image.mono (show Q ⊆ Pᶜ from fun _ hq hp => Set.disjoint_left.mp hd hp hq) e)
    (hs.mono (Set.compl_subset_compl.mpr Set.subset_union_left) e)
  obtain ⟨W,hw,hw',hw''⟩ := h.dual (Y*Z) (L*M) (mul_nonneg hL hm) (hu.right.mul hZ).1
    (fun σ => by rw [Pi.mul_apply,abs_mul]; exact mul_le_mul (hy σ) (hb σ) (abs_nonneg _) hL) hl
  rw [← mul_assoc] at hw'
  refine ⟨W,hw,hw',fun i => ?_⟩
  have he' := (he i).equal (f i * Z) ((h.raw i).mul hZ)
    (show DependsOn (f i * Z) Qᶜ from fun _ _ e => congrArg₂ (· * ·)
      ((h.localizes i).mono (show P ⊆ Qᶜ from fun _ hp hq => Set.disjoint_left.mp hd hp hq) e)
      (hs.mono (Set.compl_subset_compl.mpr Set.subset_union_right) e))
  simp only [Pi.mul_apply,mul_left_comm (g i _) (f i _),mul_left_comm (Y _) (f i _)] at he'
  simp only [Pi.mul_apply,mul_assoc]
  exact he'.trans (hw'' i)

end Opened

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
