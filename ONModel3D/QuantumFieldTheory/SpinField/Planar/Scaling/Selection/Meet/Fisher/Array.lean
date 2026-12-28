module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Channel

/-! Conditional on the preceding table, the current letters have
a product law. A change affects its own private factor and at most
one factor of the next likelihood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Reading Reference Erase Finset
open scoped Classical

variable {A I : Type} [Fintype A] (a d : A) {κ : ℝ}

theorem array_separate [Fintype I] (P : I → Law A) {i j : I} (h : i ≠ j) :
    Separate (toggle a d i) (toggle a d j) (Law.array P).mass := by
  apply Separate.prod (u := fun k (x : I → A) => (P k).mass (x k))
  intro k
  apply Separate.of_constant _ _ (commute a d i j)
  by_cases hk : k = i
  · exact Or.inr fun x => congrArg _ (away a d (show k ≠ j by rwa [hk]) x)
  exact Or.inl fun x => congrArg _ (away a d hk x)

theorem array_change [Fintype I] (P : I → Law A)
    (hκ : 0 < κ) (h : ∀ i x, κ ≤ (P i).mass x) (i : I) (x : I → A) :
    κ * (Law.array P).mass x ≤ (Law.array P).mass (toggle a d i x) := by
  change κ * (∏ k, (P k).mass (x k)) ≤ ∏ k, (P k).mass (toggle a d i x k)
  rw [← mul_prod_erase _ (fun k => (P k).mass (x k)) (mem_univ i),
    ← mul_prod_erase _ (fun k => (P k).mass (toggle a d i x k)) (mem_univ i),← mul_assoc]
  have hi := (mul_le_of_le_one_right hκ.le ((P i).le_one (x i))).trans (h i (toggle a d i x i))
  refine (mul_le_mul_of_nonneg_right hi (prod_nonneg fun k _ => ((P k).positive _).le)).trans_eq ?_
  exact congrArg (_ * ·) (prod_congr rfl fun k hk => by rw [away a d (mem_erase.mp hk).1])

variable {b : ℕ} {K : Channel b A} {S V : Finset Site} (h : K.support S ⊆ V)

theorem kernel_change (hp : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (i : ↥V) (x : ↥V → A) (y : ↥S → A) :
    κ * (Taylor.kernel h x).mass y ≤ (Taylor.kernel h (toggle a d i x)).mass y := by
  by_cases hi : i.val ∈ K.support S
  · let j : ↥(K.support S) := ⟨i.val,hi⟩
    have he (k : ↥(K.support S)) (hk : k ≠ j) :
        project h (toggle a d i x) k = project h x k :=
      away a d (show (⟨k.val,h k.property⟩ : ↥V) ≠ i from
        fun he => hk (Subtype.ext (congrArg (fun z : ↥V => z.val) he))) x
    obtain ⟨v,hv⟩ := hp.single j he
    exact dominate (p := fun u => K.rule (project h (toggle a d i x) ∘ K.address u))
      (q := fun u => K.rule (project h x ∘ K.address u)) hv
      (fun c => (mul_le_of_le_one_right hκ.le ((K.rule _).le_one c)).trans (hf _ c)) y
  have he : project h (toggle a d i x) = project h x := by
    funext k
    apply away
    intro he
    exact hi ((congrArg Subtype.val he) ▸ k.property)
  unfold Taylor.kernel
  rw [he]
  exact mul_le_of_le_one_left ((K.block _ _).positive _).le hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
