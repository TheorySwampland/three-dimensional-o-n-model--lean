module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Reflection.Moment
import MaximalCorrelation.Covariance

/-! The lower patch can be reflected into the upper half-space, where
polarization gives two positive Hankel forms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState IsLocalL2 translate)
open Stress.Fixed.Gap.Report (Test)
open StatisticalMechanics.Stiffness.Isotropy (HankelForm)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} (hr : IsReflectionPositiveState ν.toMeasure)
  (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ)

include hs in
private theorem reflect_twice (σ : Ω) : reflect i s q (reflect i s q σ) = σ := by
  rw [reflect_comp i hs,sub_self,zero_smul]
  funext x
  simp [translate]

include hr hs in
private theorem reflectedPair_comm {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) :
    reflectedPair ν i s q F G = reflectedPair ν i s q G F := by
  have hθ := reflect_preserving hr i hs q
  have he := integral_map hθ.aemeasurable (f := fun σ => F σ * G (reflect i s q σ))
    (hF.mul (hG.comp hθ.measurable)).aestronglyMeasurable
  rw [hθ.map_eq] at he
  refine he.trans (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [reflect_twice i hs q, mul_comm]

private theorem test_add_sub {F G : Ω → ℝ} {K L : ℝ} (hF : Test F K) (hG : Test G L) :
    Test (F+G) (K+L) ∧ Test (F-G) (K+L) :=
  ⟨⟨hF.1.add hG.1, fun σ => (abs_add_le (F σ) (G σ)).trans (add_le_add (hF.2 σ) (hG.2 σ))⟩,
    ⟨hF.1.sub hG.1, fun σ => (abs_sub (F σ) (G σ)).trans (add_le_add (hF.2 σ) (hG.2 σ))⟩⟩

include hr hs in
private theorem reflectedPair_polarize {F G : Ω → ℝ} {K L : ℝ}
    (hF : Test F K) (hG : Test G L) :
    reflectedPair ν i s q F G =
      (reflectedPair ν i s q (F+G) (F+G) - reflectedPair ν i s q (F-G) (F-G))/4 := by
  have hθ := (reflect_preserving hr i hs q).measurable
  have hint {X Y : Ω → ℝ} {a b : ℝ} (hX : Test X a) (hY : Test Y b) :
      Integrable (fun σ => X σ * Y (reflect i s q σ)) ν.toMeasure :=
    (hX.mul ⟨hY.1.comp hθ,fun σ => hY.2 (reflect i s q σ)⟩).integrable _
  obtain ⟨hp,hm⟩ := test_add_sub hF hG
  have he : reflectedPair ν i s q (F+G) (F+G) - reflectedPair ν i s q (F-G) (F-G) =
      2*(reflectedPair ν i s q F G + reflectedPair ν i s q G F) := by
    unfold reflectedPair
    rw [← integral_sub (hint hp hp) (hint hm hm), ← integral_add (hint hF hG) (hint hG hF),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [he, reflectedPair_comm hr i hs q hG.1 hF.1]
  ring

private theorem test_local {A : Set Site} {F : Ω → ℝ} {K : ℝ}
    (hF : Test F K) (hd : DependsOn F A) : IsLocalL2 ν.toMeasure A F :=
  ⟨hF.1,MemLp.of_bound hF.1.aestronglyMeasurable K
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hF.2 σ)),hd⟩

include hr hs in
private theorem reflectedPair_fold (w : Site) (j : ℕ) {F G : Ω → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    reflectedPair ν i s (q-j) (F ∘ reflect i s q) (G ∘ translate w) =
      ∫ σ, F σ * G (translate (w+(j:ℤ) • step i s) σ) ∂ν.toMeasure := by
  have hθ := reflect_preserving hr i hs q
  have hm : Measurable (fun σ => F (reflect i s q σ) *
        G (translate w (reflect i s (q-j) σ))) :=
    (hF.comp hθ.measurable).mul
      ((hG.comp (hr.stationary w).measurable).comp (reflect_preserving hr i hs (q-j)).measurable)
  have he := integral_map hθ.aemeasurable hm.aestronglyMeasurable
  rw [hθ.map_eq] at he
  refine he.trans (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [reflect_twice i hs q, reflect_comp i hs, sub_sub_cancel]
  apply congrArg (F σ * ·)
  apply congrArg G
  funext x
  change σ ((j:ℤ) • step i s + (w+x)) = σ ((w+(j:ℤ) • step i s)+x)
  congr 1
  abel

include hr hs in
/-- A correlation of two opposite patches is one quarter of the
difference of two positive Hankel forms. -/
theorem cross_hankel (w : Site) {A B : Set Site} (hA : A.Finite) (hB : B.Finite)
    (hleft : ∀ x ∈ A, height i s x ≤ q) (hright : ∀ x ∈ B, q ≤ height i s (w+x))
    {F G : Ω → ℝ} {K L : ℝ} (hF : Test F K) (hG : Test G L)
    (hdF : DependsOn F A) (hdG : DependsOn G B) :
    ∃ f g : ℕ → ℝ, HankelForm f ∧ HankelForm g ∧
      (∀ j, |f j| ≤ (K+L)^2 ∧ |g j| ≤ (K+L)^2) ∧
      ∀ j : ℕ, (∫ σ, F σ * G (translate (w+(j:ℤ) • step i s) σ) ∂ν.toMeasure) =
        (f j - g j)/4 := by
  let X := F ∘ reflect i s q
  let Y := G ∘ translate w
  let C := reflectSite i s q '' A
  let D := (fun x : Site => w+x) '' B
  have hX : Test X K := ⟨hF.1.comp (reflect_preserving hr i hs q).measurable,
    fun σ => hF.2 (reflect i s q σ)⟩
  have hY : Test Y L := ⟨hG.1.comp (hr.stationary w).measurable, fun σ => hG.2 (translate w σ)⟩
  have hx : IsLocalL2 ν.toMeasure C X := test_local hX (fun _ _ h => hdF
    (fun x hx => h _ ⟨x,hx,rfl⟩))
  have hy : IsLocalL2 ν.toMeasure D Y := test_local hY (fun _ _ h => hdG
    (fun x hx => h _ ⟨x,hx,rfl⟩))
  have hu : C ∪ D ⊆ {x | q ≤ height i s x} := by
    rintro x (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
    · change q ≤ height i s (reflectSite i s q y)
      rw [height_reflectSite i hs]
      linarith only [hleft y hy]
    · exact hright y hy
  have hU : (C ∪ D).Finite := (hA.image _).union (hB.image _)
  have hplus := (hx.mono Set.subset_union_left).add (hy.mono Set.subset_union_right)
  have hminus := (hx.mono Set.subset_union_left).sub (hy.mono Set.subset_union_right)
  obtain ⟨hbplus,hbminus⟩ := test_add_sub hX hY
  refine ⟨fun j => reflectedPair ν i s (q-j) (X+Y) (X+Y),
    fun j => reflectedPair ν i s (q-j) (X-Y) (X-Y),
    reflected_hankel hr i hs q hU hu hplus,reflected_hankel hr i hs q hU hu hminus,?_,?_⟩
  · intro j
    rw [pow_two]
    exact ⟨reflectedPair_bound hr i hs (q-j) hbplus hbplus,reflectedPair_bound hr i hs (q-j) hbminus hbminus⟩
  · intro j
    exact (reflectedPair_fold hr i hs q w j hF.1 hG.1).symm.trans
      (reflectedPair_polarize hr i hs (q-j) hX hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
