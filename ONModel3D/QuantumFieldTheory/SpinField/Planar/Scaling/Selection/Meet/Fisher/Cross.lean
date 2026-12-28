module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic

/-! The finite-word mixing estimate in the actual output Hilbert
space. The two tests may have different supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Reading Reference Erase Finset
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (hp : ∀ S x, 0 < entries p S x)
    {S T : Finset Site} {n D : ℕ} {C : ℝ}

theorem expand_mean (f : (↥S → A) → ℝ) :
    Mixing.mean p S f = (Hilbert.sample p hp).law ((Hilbert.tests p).expand S f) := by
  rw [← (Hilbert.sample p hp).total_average S]
  simp_rw [(Hilbert.sample p hp).average_expand (show S ⊆ S from le_rfl)]
  rfl

include hp

theorem expand_second (f : (↥S → A) → ℝ) :
    Mixing.second p S f = ‖(Hilbert.tests p).expand S f‖ :=
  (congrArg Real.sqrt ((Hilbert.sample p hp).norm_expand S f).symm).trans
    (Real.sqrt_sq (norm_nonneg _))

theorem expand_pair (f g : (↥S → A) → ℝ) :
    Mixing.mean p S (fun x => f x * g x) =
      ⟪(Hilbert.tests p).expand S f,(Hilbert.tests p).expand S g⟫ := by
  have h := (Hilbert.sample p hp).test_inner S f ((Hilbert.tests p).expand S g)
  simp_rw [(Hilbert.sample p hp).average_expand (show S ⊆ S from le_rfl)] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cross (hm : Mixing.Bound p C) (hD : n < D)
    (hs : S ⊆ box n) (ht : S ⊆ T) (f : (↥S → A) → ℝ) (g : (↥T → A) → ℝ)
    (hg : Reads (protectedSites T (box D))ᶜ g) :
    |⟪(Hilbert.tests p).expand S f,(Hilbert.tests p).expand T g⟫ -
      (Hilbert.sample p hp).law ((Hilbert.tests p).expand S f) *
        (Hilbert.sample p hp).law ((Hilbert.tests p).expand T g)| ≤
        C * Real.sqrt ((n+1:ℝ)/D) * ‖(Hilbert.tests p).expand S f‖ *
          ‖(Hilbert.tests p).expand T g‖ := by
  have hf : Reads (protectedSites T (box n)) (f ∘ project ht) := by
    intro x y he
    exact congrArg f (funext fun i => he ⟨i.val,ht i.property⟩
      (mem_filter.mpr ⟨mem_univ _,hs i.property⟩))
  have hb := hm n D (Nat.zero_lt_of_lt hD) hD T _ _ hf hg
  rw [Mixing.Cross,expand_pair hp,expand_mean hp,expand_mean hp,
    expand_second hp,expand_second hp,← Tests.expand_refine] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
