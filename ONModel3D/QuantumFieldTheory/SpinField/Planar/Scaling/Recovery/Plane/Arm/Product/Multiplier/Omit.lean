module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refresh.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side

/-! A multiplier independent of one coordinate is determined by the other side records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory MeasurableSpace Function
open scoped InnerProductSpace

private theorem commute_preimage_generated {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (ν : Measure Y) {φ : Y → A} (hφ : Measurable φ) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    {P : Set (Set A)} (hgen : ‹MeasurableSpace A› = generateFrom P) (hpi : IsPiSystem P)
    (h : ∀ s ∈ P, ∀ hs : MeasurableSet s, Commute T (cut ν (φ ⁻¹' s) (hφ hs)))
    (s : Set A) (hs : MeasurableSet s) : Commute T (cut ν (φ ⁻¹' s) (hφ hs)) := by
  refine MeasurableSpace.induction_on_inter
    (C := fun s hs => Commute T (cut ν (φ ⁻¹' s) (hφ hs))) hgen hpi ?_ ?_ ?_ ?_ s hs
  · apply (commute_iff_integrals ν T _ _).mpr
    intro x y
    simp
  · intro t ht
    exact h t ht (hgen ▸ measurableSet_generateFrom ht)
  · intro t ht hT
    apply (commute_iff_integrals ν T _ _).mpr
    intro x y
    have htotal : (∫ z, ⟪x z, (T.adjoint y) z⟫_ℂ ∂ν) = ∫ z, ⟪(T x) z, y z⟫_ℂ ∂ν := by
      rw [← L2.inner_def, ← L2.inner_def, T.adjoint_inner_right]
    rw [Set.preimage_compl, setIntegral_compl (hφ ht) (L2.integrable_inner x (T.adjoint y)),
      setIntegral_compl (hφ ht) (L2.integrable_inner (T x) y), htotal,
      (commute_iff_integrals ν T _ (hφ ht)).mp hT x y]
  · intro t hd ht hT
    apply (commute_iff_integrals ν T _ _).mpr
    intro x y
    have hdp : Pairwise (Disjoint on fun i => φ ⁻¹' t i) :=
      fun _ _ hij => (hd hij).preimage φ
    rw [Set.preimage_iUnion,
      integral_iUnion (fun i => hφ (ht i)) hdp (L2.integrable_inner x (T.adjoint y)).integrableOn,
      integral_iUnion (fun i => hφ (ht i)) hdp (L2.integrable_inner (T x) y).integrableOn]
    exact tsum_congr fun i => (commute_iff_integrals ν T _ (hφ (ht i))).mp (hT i) x y

variable {I C X : Type*} [Fintype I] [Nontrivial I] [Nonempty X] [DecidableEq I]
variable [MeasurableSpace C] [MeasurableSpace X]

theorem Chart.commute_omit (q : Chart I C X) (i : I) (T : q.space →L[ℂ] q.space)
    (h : ∀ k, k ≠ i → ∀ s (hs : MeasurableSet s), Commute T (q.side k s hs))
    (f : C × (I → X) → ℂ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ z, ‖f z‖ ≤ K)
    (hi : ∀ z x, f (redraw i z x) = f z) : Commute T (multiplier q.law f hf hb) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨j, hj⟩ := exists_ne i
  let φ (z : C × (I → X)) := redraw i z x₀
  have hφ : Measurable φ := (measurable_redraw i).comp measurable_prodMk_right
  have hread (k : I) (s : Set (C × X)) (hs : MeasurableSet s) :
      Commute T (cut q.law
        (φ ⁻¹' (fun z : C × (I → X) => (z.1, z.2 k)) ⁻¹' s)
        (hφ (measurable_side k hs))) := by
    by_cases hki : k = i
    · subst k
      let p (z : C × X) := (z.1, x₀)
      have hp : Measurable p := measurable_fst.prodMk measurable_const
      have he : (φ ⁻¹' (fun z : C × (I → X) => (z.1, z.2 i)) ⁻¹' s) =
          (fun z : C × (I → X) => (z.1, z.2 j)) ⁻¹' (p ⁻¹' s) := by
        ext z
        simp [φ, redraw, p]
      rw [cut_congr q.law (hs := hφ (measurable_side i hs))
        (ht := measurable_side j (hp hs)) he]
      exact h j hj _ (hp hs)
    · have he : (φ ⁻¹' (fun z : C × (I → X) => (z.1, z.2 k)) ⁻¹' s) =
          (fun z : C × (I → X) => (z.1, z.2 k)) ⁻¹' s := by
        ext z
        simp [φ, redraw, Function.update_of_ne hki]
      rw [cut_congr q.law (hs := hφ (measurable_side k hs)) (ht := measurable_side k hs) he]
      exact h k hki s hs
  have hall (S : Set (C × (I → X))) (hs : MeasurableSet S) :
      Commute T (cut q.law (φ ⁻¹' S) (hφ hs)) := by
    classical
    let M (k : I) := MeasurableSpace.comap (fun z : C × (I → X) => (z.1, z.2 k)) inferInstance
    let P := piiUnionInter (fun k => {U | MeasurableSet[M k] U}) Set.univ
    have hgen : (inferInstance : MeasurableSpace (C × (I → X))) = generateFrom P :=
      side_generate.trans (by
        simpa only [Set.mem_univ, iSup_pos] using
          (generateFrom_piiUnionInter_measurableSet M Set.univ).symm)
    have hpi : IsPiSystem P := isPiSystem_piiUnionInter _ (fun k => @isPiSystem_measurableSet _ (M k)) _
    have hm (k : I) : M k ≤ (inferInstance : MeasurableSpace (C × (I → X))) :=
      measurable_iff_comap_le.mp (measurable_side k)
    refine commute_preimage_generated q.law hφ T hgen hpi ?_ S hs
    rintro _ ⟨a, _, U, hU, rfl⟩ ht
    have hF (k : I) (hk : k ∈ a) : MeasurableSet (U k) := hm k _ (hU k hk)
    have hC (k : I) (hk : k ∈ a) : Commute T (cut q.law (φ ⁻¹' U k) (hφ (hF k hk))) := by
      obtain ⟨v, hv, huv⟩ := measurableSet_comap.mp (hU k hk)
      rw [← cut_congr q.law (hs := hφ (measurable_side k hv)) (ht := hφ (hF k hk))
        (congrArg (fun s => φ ⁻¹' s) huv)]
      exact hread k v hv
    have he : (φ ⁻¹' ⋂ k ∈ a, U k) = ⋂ k ∈ a, φ ⁻¹' U k := Set.preimage_iInter₂
    have hpre := hφ ht
    rw [he] at hpre
    rw [cut_congr q.law (hs := hφ ht) (ht := hpre) he]
    exact commute_finset q.law T (fun k => φ ⁻¹' U k) a (fun k hk => hφ (hF k hk)) hC hpre
  have hcomm := commute_local q.law φ hφ T hall f hf hb
  have he : f ∘ φ = f := funext fun z => hi z x₀
  rw [multiplier_eq q.law (hg := hf) (hc := hb) he] at hcomm
  exact hcomm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
