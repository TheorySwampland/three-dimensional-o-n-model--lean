module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column
import Mathlib.Tactic.Positivity

/-! The true iterated channel and its response to one initial letter.
The depth index n means n+1 steps, so all output probabilities are
strictly positive even for fixed deterministic inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open Reference UniqueCFT.Report Finset
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)

/-- Distinct mother cells have disjoint fine inputs. -/
def Private : Prop :=
  ∀ (x y : Site) (j k : ↥K.cell), b • x + j.val = b • y + k.val → x = y

/-- Sites needed at the bottom of the tree. -/
def inputs (S : Finset Site) : ℕ → Finset Site
  | 0 => K.support S
  | n+1 => K.support (inputs S n)

def rows (S : Finset Site) : (n : ℕ) → (↥(inputs K S n) → A) → Law (↥S → A)
  | 0 => K.block S
  | n+1 => fun x => (K.block (inputs K S n) x).bind (rows S n)

def Floor (κ : ℝ) : Prop := ∀ x y, κ ≤ (K.rule x).mass y

theorem floor [Nonempty A] : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ Floor K κ := by
  obtain ⟨κ,hκ,h⟩ := K.positive
  exact ⟨min κ (1/2),lt_min hκ (by norm_num),(min_le_right _ _).trans_lt (by norm_num),
    fun x y => (min_le_left _ _).trans (h x y)⟩

variable {K} {κ : ℝ}

theorem Private.single (h : Private K) {S : Finset Site} (i : ↥(K.support S))
    {x y : ↥(K.support S) → A} (hxy : ∀ j, j ≠ i → x j = y j) :
    ∃ v : ↥S, ∀ u : ↥S, u ≠ v →
      K.rule (x ∘ K.address u) = K.rule (y ∘ K.address u) := by
  obtain ⟨v,hv,hi⟩ := mem_biUnion.mp i.property
  obtain ⟨k,hk,he⟩ := mem_image.mp hi
  refine ⟨⟨v,hv⟩,fun u hu => congrArg K.rule (funext fun j => hxy _ ?_)⟩
  intro hj
  exact hu (Subtype.ext (h _ v j ⟨k,hk⟩ ((congrArg Subtype.val hj).trans he.symm)))

theorem Private.first (h : Private K) (hf : Floor K κ) (hκ : 0 < κ)
    (S : Finset Site) (i : ↥(K.support S)) (x y : ↥(K.support S) → A)
    (hxy : ∀ j, j ≠ i → x j = y j) (z : ↥S → A) :
    (K.block S x).mass z ≤ (1+κ⁻¹) * (K.block S y).mass z := by
  obtain ⟨v,hv⟩ := h.single i hxy
  have hp (a : A) : κ * (K.rule (x ∘ K.address v)).mass a ≤
      (K.rule (y ∘ K.address v)).mass a :=
    (mul_le_of_le_one_right hκ.le ((K.rule _).le_one _)).trans (hf _ _)
  have he : κ * (K.block S x).mass z ≤ (K.block S y).mass z :=
    dominate (p := fun u => K.rule (y ∘ K.address u)) (q := fun u => K.rule (x ∘ K.address u))
      (fun j hj => (hv j hj).symm) hp z
  rw [add_mul,one_mul]
  exact le_add_of_nonneg_of_le ((K.block S y).positive z).le ((le_inv_mul_iff₀ hκ).mpr he)

theorem Private.relative (h : Private K) (hf : Floor K κ) (hκ : 0 < κ) (S : Finset Site)
    (n : ℕ) (i : ↥(inputs K S n)) (x y : ↥(inputs K S n) → A)
    (hxy : ∀ j, j ≠ i → x j = y j) (z : ↥S → A) :
    (rows K S n x).mass z ≤ (1+(1-κ)^n * κ⁻¹) * (rows K S n y).mass z := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact h.first hf hκ S i x y hxy z
  | succ n ih =>
    obtain ⟨v,hv⟩ := h.single (S := inputs K S n) i hxy
    have hp (a : A) : κ * (K.rule (y ∘ K.address v)).mass a ≤
        (K.rule (x ∘ K.address v)).mass a :=
      (mul_le_of_le_one_right hκ.le ((K.rule _).le_one _)).trans (hf _ _)
    rw [pow_succ',mul_assoc]
    exact contract (p := fun u => K.rule (x ∘ K.address u))
      (q := fun u => K.rule (y ∘ K.address u)) hv hp
      (f := fun a => (rows K S n a).mass z) (ih v)

theorem Private.influence (h : Private K) (hf : Floor K κ) (hκ : 0 < κ) (S : Finset Site)
    (n : ℕ) : Influence (rows K S n) (fun _ => (1-κ)^n * κ⁻¹) := by
  intro i x y hxy z
  rw [← Real.log_div ((rows K S n x).positive z).ne' ((rows K S n y).positive z).ne']
  apply (Real.log_le_sub_one_of_pos (div_pos ((rows K S n x).positive z)
    ((rows K S n y).positive z))).trans
  rw [sub_le_iff_le_add,add_comm _ 1,div_le_iff₀ ((rows K S n y).positive z)]
  exact h.relative hf hκ S n i x y hxy z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
