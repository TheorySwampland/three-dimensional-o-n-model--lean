module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Hidden
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Range

/-! Posterior variance on actual adjacent layers controls a sum of
changes on an arbitrary set of fine sites. Neither the set of changed
sites nor the terminal observation window enters the prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Reading Reference Erase Finset
open scoped Classical

variable {A : Type} [Fintype A] (a d : A) {b : ℕ} {K : Channel b A}
    {S U V : Finset Site} (h : K.support S ⊆ V)
    {κ : ℝ} {J : Finset (↥V)} {f : (↥V → A) → ℝ}

def Local (U : Finset Site) (J : Finset (↥V)) (f : (↥V → A) → ℝ) :=
  ∀ i ∈ J, ∀ j ∈ J, ¬ Near U i j → ∀ x,
    change (toggle a d j) f (toggle a d i x) = change (toggle a d j) f x

theorem floor_weight (hp : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (z : ↥(K.support V) → A) (y : ↥S → A) (i : ↥V) (x : ↥V → A) :
    κ^2 * weights (K.block V z) (Taylor.kernel h) y x ≤
      weights (K.block V z) (Taylor.kernel h) y (toggle a d i x) := by
  unfold weights
  rw [sq,mul_mul_mul_comm]
  exact mul_le_mul (array_change a d (fun u => K.rule (z ∘ K.address u)) hκ
      (fun _ => hf _) i x) (kernel_change a d h hp hf hκ hu i x y)
    (mul_nonneg hκ.le ((Taylor.kernel h x).positive y).le)
    ((K.block V z).positive _).le

theorem local_score (hU : K.cell ⊆ U) (hl : Local a d U J f)
    (z : ↥(K.support V) → A) (y : ↥S → A)
    (i : ↥V) (hi : i ∈ J) (j : ↥V) (hj : j ∈ J) (hij : ¬ Near U i j) (x : ↥V → A) :
    score (weights (K.block V z) (Taylor.kernel h) y) (toggle a d j) f (toggle a d i x) =
      score (weights (K.block V z) (Taylor.kernel h) y) (toggle a d j) f x := by
  have hn : i ≠ j := fun he => hij (he ▸ near_self U i)
  have hc : Separate (toggle a d i) (toggle a d j)
      (weights (K.block V z) (Taylor.kernel h) y) :=
    (array_separate a d (fun u => K.rule (z ∘ K.address u)) hn).mul
      (kernel_separate a d h hU hij y)
  unfold score
  rw [hl i hi j hj hij,hc.invariant (positive _ _ _) x]

variable [MeasurableSpace A] [MeasurableSingletonClass A] {p q : Letters A}

theorem channel (hp : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (hU : K.cell ⊆ U) (hl : Local a d U J f)
    (hp' : ∀ W x, 0 < entries p W x) (hq : ∀ W x, 0 < entries q W x)
    (hk : K.push p = q) (g : (↥V → A) → ℝ) :
    κ^2 / (1+κ^2) * energy (entries q V) J (toggle a d) g -
      energy (entries q V) J (toggle a d) (f-g) ≤
        2 * (offsets U).card * Coefficient.feedback (Taylor.table q hq V) (Taylor.kernel h) g g := by
  let π := Taylor.table p hp' (K.support V)
  have he : π.bind (K.block V) = Taylor.table q hq V := by
    ext x
    change _ = entries q V x
    rw [← hk,K.update]
    rfl
  have hb := hidden π (K.block V) (Taylor.kernel h) f g J (toggle a d) (Near U) (twice a d)
    (sq_nonneg κ) (fun z y i _ => floor_weight a d h hp hf hκ hu z y i)
    (near_symm U) (local_score a d h hU hl) (offsets_pos U) (fun i _ => near_card U J i)
  rw [he] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
