module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Result

/-!
# Moving labels next to fixed labels at the same sites

The old record may read a white label at a site of the moving panel. As long
as no moving label coincides with an old one, the noise of the moving label is
read at one further precision, which no old label has. The old labels keep
their own coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Magnetic

/-- Exchange the label c with the label v z at each site z of W. -/
def transfer (W : Finset Site) (c : ℝ) (v : Site → ℝ) : Equiv.Perm White.Tag where
  toFun j := (j.1,(if j.1 ∈ W then Equiv.swap c (v j.1) else Equiv.refl ℝ) j.2)
  invFun j := (j.1,(if j.1 ∈ W then Equiv.swap c (v j.1) else Equiv.refl ℝ) j.2)
  left_inv j := by by_cases h : j.1 ∈ W <;> simp [h]
  right_inv j := by by_cases h : j.1 ∈ W <;> simp [h]

/-- Keep the coordinates of D and read every other label at precision c. -/
def fixed (D : Finset White.Tag) (c : ℝ) (p : Magnetic.Sample) : Magnetic.Sample :=
  ((p.1.1,fun j => p.1.2 (if j ∈ D then j else (j.1,c))),p.2)

theorem measurable_fixed (D : Finset White.Tag) (c : ℝ) : Measurable (fixed D c) :=
  ((measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply (if j ∈ D then j else (j.1,c))).comp
      (measurable_snd.comp measurable_fst))).prodMk measurable_snd

variable {W : Finset Site} {D : Finset White.Tag} {c : ℝ}

theorem integral_fixed {J : Finset Site} {A : Finset Magnetic.Tag} {v : Site → ℝ}
    {f : Magnetic.Sample → ℝ} (hc : ∀ j ∈ D, j.2 ≠ c) (hn : ∀ z ∈ W, (z,v z) ∉ D)
    (hm : Measurable f) (hf : Magnetic.On J (D ∪ tags W v) A f) :
    (∫ p, f p ∂base) = ∫ p, f (fixed D c p) ∂base := by
  let h : Magnetic.Sample → Magnetic.Sample := fun p =>
    ((p.1.1,fun j => p.1.2 (transfer W c v j)),p.2)
  have hp : MeasurePreserving h base base := ((MeasurePreserving.id White.spins).prod
    (permute_preserving (Heat.noise (Fin 2)) (transfer W c v))).prod (MeasurePreserving.id bits)
  have he (p : Magnetic.Sample) : f (h p) = f (fixed D c p) := by
    refine hf _ _ (fun _ _ => rfl) (fun j hj => ?_) fun _ _ => rfl
    change p.1.2 (transfer W c v j) = p.1.2 (if j ∈ D then j else (j.1,c))
    refine congrArg p.1.2 ?_
    change (j.1,(if j.1 ∈ W then Equiv.swap c (v j.1) else Equiv.refl ℝ) j.2) = _
    rcases mem_union.mp hj with hd | ht
    · rw [ite_eq_left hd]
      by_cases hw : j.1 ∈ W
      · have h₁ : j.2 ≠ v j.1 := fun e => hn j.1 hw (by rw [← e]; exact hd)
        rw [ite_eq_left hw,Equiv.swap_apply_of_ne_of_ne (hc j hd) h₁]
      · rw [ite_eq_right hw,Equiv.refl_apply]
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      rw [ite_eq_right (hn z hz),ite_eq_left hz,Equiv.swap_apply_right]
  refine Eq.trans ?_ (integral_congr_ae (.of_forall he))
  conv_lhs => rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable

variable {T : Type} [MeasurableSpace T] {v : T → Site → ℝ}

theorem measurable_fixed_density (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (A : Finset Magnetic.Tag) (hn : ∀ t, ∀ z ∈ W, (z,v t z) ∉ D)
    (hv : ∀ z ∈ W, Measurable fun t => v t z) :
    Measurable fun q : T × Magnetic.Sample =>
      Magnetic.density ν X U J (D ∪ tags W (v q.1)) A (fixed D c q.2) := by
  let F (r : (T × Magnetic.Sample) × Pattern 2 (U \ J)) : Magnetic.Sample :=
    Magnetic.fill (U \ J) (fixed D c r.1.2,r.2)
  have hF : Measurable F := (Magnetic.measurable_fill (U \ J)).comp
    (((measurable_fixed D c).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hσ : Measurable fun r => (F r).1.1 := (measurable_fst.comp measurable_fst).comp hF
  have he (z : Site) (hz : z ∈ W) :
      Measurable fun r => White.entry X (z,v r.1.1 z) (F r).1 := by
    have h₀ (r : (T × Magnetic.Sample) × Pattern 2 (U \ J)) :
        (F r).1.2 (z,v r.1.1 z) = r.1.2.1.2 (z,c) := by
      change r.1.2.1.2 (if (z,v r.1.1 z) ∈ D then (z,v r.1.1 z) else (z,c)) = _
      rw [ite_eq_right (hn r.1.1 z hz)]
    unfold White.entry White.score
    simp only [h₀]
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have h₁ : Measurable fun r : (T × Magnetic.Sample) × Pattern 2 (U \ J) =>
        Real.sqrt (v r.1.1 z / X) * Channel.signal z (F r).1.1 k :=
      (((hv z hz).comp (measurable_fst.comp measurable_fst)).div_const X).sqrt.mul
        ((measurable_pi_apply k).comp ((Channel.continuous_signal z).measurable.comp hσ))
    have h₂ : Measurable fun r : (T × Magnetic.Sample) × Pattern 2 (U \ J) =>
        r.1.2.1.2 (z,c) k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply (z,c)).comp
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    exact (h₁.mul h₂).sub ((h₁.pow_const 2).div_const 2)
  have hs (t : T) (p : White.Sample) : (∑ j ∈ D ∪ tags W (v t), White.entry X j p) =
      (∑ j ∈ D, White.entry X j p) + ∑ z ∈ W, White.entry X (z,v t z) p := by
    have hd : Disjoint D (tags W (v t)) := disjoint_left.mpr fun j hj ht => by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      exact hn t z hz hj
    rw [sum_union hd]
    exact congrArg (_ + ·) (sum_image fun _ _ _ _ h => congrArg Prod.fst h)
  have hw : Measurable fun r => Magnetic.weight ν X U (D ∪ tags W (v r.1.1)) A (F r) := by
    simp only [Magnetic.weight,White.weight,hs]
    exact (((Budget.continuous_actual ν U).measurable.comp hσ).mul
      ((Finset.measurable_fun_sum D fun j _ =>
        (White.measurable_entry X j).comp (measurable_fst.comp hF)).add
          (Finset.measurable_fun_sum W he)).exp).mul ((measurable_factor A).comp hF)
  exact (hw.stronglyMeasurable.integral_prod_right' (ν := reference 2 (U \ J))).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable
end
