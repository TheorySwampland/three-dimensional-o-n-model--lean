module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Near
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Uniform construction of the four endpoint weights

The support bound and the free prediction at the inner radius enter
only through one common multiplier. The distant endpoint may have
arbitrary internal symmetry.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Construction
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {s t : ℕ} {A B C : ℝ}

private theorem window_subset (s : ℕ) : Report.window 128 s ⊆ box (4*128*s) \ box s :=
  Finset.sdiff_subset_sdiff (Cut.box_subset (by omega)) (Finset.Subset.refl _)

private theorem near_weights (hi : Report.InnerBound 128 s t A) (ht : 0 < t) (hts : t ≤ s)
    (ha : 0 ≤ A) (hX : IsScalarProbe X) (hx : DependsOn X (box t : Set Site))
    (hB : 1 ≤ B) (hp : prediction X t ≤ B) (hC : A ≤ C) :
    ∃ f d : Observable, Near s X f (C*B) ∧ Near s 1 d (C*B) ∧ IsEven f := by
  obtain ⟨f,hf,hs,he,hb,hu⟩ := even_weight hi (by decide) ht hts ha hX hx
  have h1 : IsBoundedObservable (1 : Observable) := .of_continuous continuous_const
  obtain ⟨d,hd,hs',hb',hu'⟩ := hi.weight (by decide) ht hts ha h1 (fun _ _ _ => rfl)
  have hu1 : prediction (1 : Observable) t ≤ 1 := by
    simpa only [Pi.one_apply, abs_one, integral_const, probReal_univ, one_smul] using
      prediction_le_integral ht h1.1 (h1.integrable _)
  refine ⟨f,d,⟨hf,hs,?_,?_⟩,⟨hd,hs',?_,?_⟩,he⟩
  · exact fun σ => (hb σ).trans (mul_le_mul hC hp (prediction_nonneg _ _) (ha.trans hC))
  · exact fun H hH hh => hu H hH (hh.mono (Finset.coe_subset.mpr (window_subset s)))
  · exact fun σ => (hb' σ).trans (mul_le_mul hC (hu1.trans hB)
      (prediction_nonneg _ _) (ha.trans hC))
  · exact fun H hH hh => hu' H hH (hh.mono (Finset.coe_subset.mpr (window_subset s)))

private theorem restore_weight (ho : Report.OuterBound ν (128*s) A)
    (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s) (ha : 0 ≤ A)
    (hC : A ≤ C) (hB : 1 ≤ B) :
    ∃ ρ : Observable, Far ν s 1 ρ (C*B) ∧ ∀ σ, 0 ≤ ρ σ := by
  obtain ⟨ρ,hρ,hl,hp,hb,he⟩ := ho.weight hν (by omega) ha
  refine ⟨ρ,⟨hρ,hl,fun σ => (hb σ).trans
    (hC.trans (le_mul_of_one_le_right (ha.trans hC) hB)),?_⟩,hp⟩
  intro H hH hh
  simpa only [Pi.one_apply, mul_one] using he H hH hh

theorem frames (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, let s := 64*t
      ∀ x : Site, 16 * ((2*(128*s) : ℕ) : ℝ) < ‖x‖ →
      ∀ X Y : Observable, IsScalarProbe X → DependsOn X (box t : Set Site) →
        IsBoundedObservable Y → DependsOn Y (box t : Set Site) →
      ∀ B : ℝ, 1 ≤ B → prediction X t ≤ B → prediction Y t ≤ B →
        Nonempty (Frame ν s X (fun σ => Y (moveSpin x σ)) (C*B)) := by
  obtain ⟨A,hA,hi⟩ := Report.near_control ht
  obtain ⟨D,hD,ho⟩ := Report.outer_control hν ht
  obtain ⟨E,hE,he⟩ := outer_weight hν ht
  obtain ⟨P,hP,hp⟩ := predictionComparison ht
  let C := max (max A D) (E*P)
  have ha : A ≤ C := le_max_of_le_left (le_max_left _ _)
  have hd : D ≤ C := le_max_of_le_left (le_max_right _ _)
  have hu : Tendsto (fun t : ℕ => 128*(64*t)) atTop atTop :=
    tendsto_atTop_mono (fun t => by change t ≤ 128*(64*t); omega) tendsto_id
  refine ⟨C,hA.trans_le ha,?_⟩
  filter_upwards [hi,hp,hu.eventually he,eventually_gt_atTop 0]
    with t hi hp he ht s x hx X Y hX hs hY hy B hB hb hb'
  obtain ⟨f,d,hf,hδ,hfe⟩ := near_weights (hi 128 (by decide)) ht (by omega) hA.le hX hs hB hb ha
  obtain ⟨ρ,hρ,hρ'⟩ := restore_weight (ho (128*s) (by unfold s; omega)) hν
    (by unfold s; omega) hD.le hd hB
  have hm : t ≤ 2*(128*s) := by unfold s; omega
  obtain ⟨g,hg,hl,hb'',her⟩ := he x hx Y hY (dependsOn_box_mono hm hy)
  refine ⟨⟨f,g,d,ρ,hf,⟨hg,hl,?_,her⟩,hδ,hρ,hfe,hρ',hX.bounded,dependsOn_box_mono hm hs⟩⟩
  intro σ
  refine (hb'' σ).trans ?_
  have hh := (hp Y hY hy _ hm).trans (mul_le_mul_of_nonneg_left hb' hP.le)
  refine (mul_le_mul_of_nonneg_left hh hE.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
