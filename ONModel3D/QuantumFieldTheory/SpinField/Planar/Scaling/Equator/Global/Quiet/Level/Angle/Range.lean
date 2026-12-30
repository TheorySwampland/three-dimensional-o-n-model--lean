module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Product
import Mathlib.Topology.Order.LeftRightNhds

/-! Every ordered word remains ordered in an interval of small angles.
In this interval rotation of the samples agrees with rotation of the
Laplace kernel at imaginary rapidity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation
open Recovery.Plane.Embedding (pull)
open UniqueCFT (OrderedTest)
open scoped Topology

variable {m : ℕ} {θ α : ℝ} {u : OrderedTest m}

/-- Strict order of heights throughout the Cartesian product of supports. -/
structure InOrder (u : OrderedTest m) (θ : ℝ) : Prop where
  first : ∀ i x, x ∈ tsupport ⇑(u.f i) → 0 < height θ x
  mono : ∀ i j, i < j → ∀ x ∈ tsupport ⇑(u.f i), ∀ y ∈ tsupport ⇑(u.f j), height θ x < height θ y

theorem exists_angles (u : OrderedTest m) : ∃ α > 0, ∀ θ ∈ Icc 0 α, InOrder u θ := by
  have h₁ (i : Fin m) : ∀ᶠ θ in 𝓝 (0:ℝ), ∀ x ∈ tsupport ⇑(u.f i), 0 < height θ x := by
    apply (u.compact i).isCompact.eventually_forall_of_forall_eventually
    intro x hx
    have ho : IsOpen {p : ℝ × Point 2 | 0 < height p.1 p.2} :=
      isOpen_lt continuous_const (by unfold height; fun_prop)
    exact ho.mem_nhds (by simpa [height] using u.positive i x hx)
  have h₂ (i j : Fin m) : ∀ᶠ θ in 𝓝 (0:ℝ), i < j →
      ∀ x ∈ tsupport ⇑(u.f i), ∀ y ∈ tsupport ⇑(u.f j), height θ x < height θ y := by
    by_cases hij : i < j
    · have h : ∀ᶠ θ in 𝓝 (0:ℝ), ∀ p ∈ tsupport ⇑(u.f i) ×ˢ tsupport ⇑(u.f j),
          height θ p.1 < height θ p.2 := by
        apply ((u.compact i).isCompact.prod (u.compact j)).eventually_forall_of_forall_eventually
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        have ho : IsOpen {p : ℝ × Point 2 × Point 2 | height p.1 p.2.1 < height p.1 p.2.2} :=
          isOpen_lt (by unfold height; fun_prop) (by unfold height; fun_prop)
        exact ho.mem_nhds (by simpa [height] using u.ordered i j hij x hx y hy)
      exact h.mono fun _ hv _ x hx y hy => hv (x,y) ⟨hx,hy⟩
    · exact .of_forall fun _ h => absurd h hij
  have ht : ∀ᶠ θ in 𝓝 (0:ℝ), InOrder u θ := by
    filter_upwards [eventually_all.mpr h₁,eventually_all.mpr (fun i => eventually_all.mpr (h₂ i))]
      with θ h₁' h₂'
    exact ⟨h₁',h₂'⟩
  exact mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds ht)

/-- The rotated ordered word. -/
def InOrder.turn (h : InOrder u θ) : OrderedTest m where
  f i := angleTest θ (u.f i)
  compact i := (u.compact i).comp_homeomorph (anglePoint θ).symm.toHomeomorph
  positive i x hx := by
    have hi := h.first i _ ((angleTest_support _ _).mp hx)
    rwa [← anglePoint_zero,ContinuousLinearEquiv.apply_symm_apply] at hi
  ordered i j hij x hx y hy := by
    have hi := h.mono i j hij _ ((angleTest_support _ _).mp hx) _ ((angleTest_support _ _).mp hy)
    rwa [← anglePoint_zero,← anglePoint_zero,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hi

theorem InOrder.kernel (h : InOrder u θ) (p : Config 2 m) :
    laplace (wordTest u) (θ * Complex.I) p = laplace (wordTest h.turn) 0 p := by
  refine laplace_angle θ _ _ (fun x => ?_) p
  rw [wordTest_apply,wordTest_apply]
  exact Finset.prod_congr rfl fun i _ =>
    congrArg (fun y => (u.f i y : ℂ)) ((anglePoint θ).symm_apply_apply _)

theorem InOrder.sample {Q : FieldLaw 2} (hQ : FirstZero.RegularLaw Q)
    (ht : MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (h : InOrder u θ) (l : Fin m → Fin 2) :
    sampleWord hQ l h.turn = pull ht (sampleWord hQ l u) := by
  apply Lp.ext
  refine (sampleWord_ae hQ l h.turn).trans (EventuallyEq.trans (.of_forall fun w => ?_)
    ((Lp.coeFn_compMeasurePreserving _ ht).trans
      (ht.quasiMeasurePreserving.ae_eq_comp (sampleWord_ae hQ l u))).symm)
  exact congrArg Complex.ofReal (Finset.prod_congr rfl fun i _ => angleTest_read w θ (l i) (u.f i))

/-- A common interval of order gives a compact chamber for the boost. -/
theorem word_chamber (h : ∀ θ ∈ Icc 0 α, InOrder u θ) :
    ∃ K : Set (Config 2 m), Chamber K α ∧ tsupport ⇑(wordTest u) ⊆ K := by
  let K : Set (Config 2 m) := {x | ∀ i, x i ∈ tsupport ⇑(u.f i)}
  have hk : IsCompact K := isCompact_pi_infinite fun i => (u.compact i).isCompact
  refine ⟨K,⟨hk,fun x hx θ ht i => ((h θ ht).first i _ (hx i)).le,
    fun x hx θ ht i j hij => ((h θ ht).mono i j hij _ (hx i) _ (hx j)).le⟩,
    closure_minimal (fun x hx i => ?_) hk.isClosed⟩
  have he : (∏ i, (u.f i (x i) : ℂ)) ≠ 0 := (wordTest_apply _ _).symm.trans_ne hx
  exact subset_tsupport _ (Complex.ofReal_ne_zero.mp (Finset.prod_ne_zero_iff.mp he i (Finset.mem_univ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
