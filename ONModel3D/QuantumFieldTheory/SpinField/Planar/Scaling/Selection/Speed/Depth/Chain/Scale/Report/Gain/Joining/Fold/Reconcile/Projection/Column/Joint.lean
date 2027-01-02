module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Radius

/-! Keep both tests for the same outer list on one kernel. The direct
and parent insertions retain their full error estimates against any
inside test. The comparison between forecasts uses only the charges
of the individual rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset TreeJet WordJet
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {S : Finset Site} {U : Set Site}
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η E : ℝ} {T : Kernel (↥S → A) I}
    {F G : (↥S → A) → Direction} {u v : I → Direction}

structure Side (Q : Model (↥S → A)) (k : ℕ) (r s : ℝ) (U : Set Site)
    (T : Kernel (↥S → A) I) (F G : (↥S → A) → Direction)
    (u v : I → Direction) (M B η E : ℝ) : Prop where
  fine : Pair Q k r U F (report T u) M η
  parent : Pair Q k r U G (report T v) M η
  first : ∀ i, testNorm k r (u i) ≤ B
  second : ∀ i, testNorm k r (v i) ≤ B
  gap : Q.fare T k s (u-v) ≤ E

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → Type} [∀ i, Fintype (J i)]
    {D : ι → Set Site} {P : ∀ i, Kernel (↥S → A) (J i)}
    {f g : ι → (↥S → A) → Direction} {a b : ∀ i, J i → Direction}

local notation "d" => Fintype.card ι

omit [DecidableEq ι] in
theorem product (hM : 1 ≤ M) (h : ∀ i, Pair Q k r (D i) (f i) (g i) M η)
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) :
    Pair Q k r (⋃ i, D i) (∏ i, f i) (∏ i, g i) (M^d) (η*d*M^d) := by
  have hw (i) : Weight Q k r (D i) (f i) (g i) M η 1 := by
    rw [Weight,pow_one,Nat.cast_one,mul_one]
    exact (h i).mono (Set.Subset.refl _) le_rfl
      (le_mul_of_one_le_right (h i).nonneg hM)
  have hh := Weight.product univ (fun i _ => hw i) (fun _ _ _ _ he => hd he)
  simpa only [Weight,mem_univ,Set.iUnion_true,sum_const,card_univ,smul_eq_mul,mul_one] using hh

theorem joint (hM : 1 ≤ M) (hB : 1 ≤ B) (hs : 0 ≤ s) (hr : s ≤ r)
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) {L : ℝ}
    (h : ∀ i, Exchange.Projection.Pair Q (P i) (D i) k r s M B η E (f i) (g i) (a i) (b i))
    (hc : ∀ i, Q.fare (P i) k s (a i-b i) ≤ L) :
    Side Q k r s (⋃ i, D i) (Kernel.independent P) (∏ i, f i) (∏ i, g i)
      (fun y => ∏ i, a i (y i)) (fun y => ∏ i, b i (y i)) (M^d) (B^d) (η*d*M^d) (d*L*B^d) := by
  have hf := product hM (fun i => (h i).fine.weak) hd
  have hg := product hM (fun i => (h i).parent.weak) hd
  rw [report_independent] at hf hg
  exact ⟨hf,hg,product_bound (zero_le_one.trans hB) (fun i => (h i).fine.bound),
    product_bound (zero_le_one.trans hB) (fun i => (h i).parent.bound),
    changed_fare Q P a b hB (fun i => (h i).fine.small hs hr)
      (fun i => (h i).parent.small hs hr) hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
