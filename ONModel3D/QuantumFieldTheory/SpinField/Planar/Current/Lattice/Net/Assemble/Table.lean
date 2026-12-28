module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Approximant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Exponential

/-!
# A symmetric function of finitely many readings

All readings of the cubes and their reflected copies are collected in one
block. A finite sum of products of bounded continuous functions is averaged
with its reflection. On the field it is an even square integrable function
which is carried by the cubes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Current.Lattice.Identify (sampled)
open Current.Lattice.Unique (flip flip_flip)
open scoped Topology RealInnerProductSpace
open Current.Lattice.Unique (flipTest flipTest_compact flipTest_support flipMatrix flipMatrix_symm
  flipMatrix_mulVec flipMatrix_orthogonal mirrorSpace regionSpace Within blocks table_mem)
open Stress.Shear.Net (Space Law.motion Law.motion_preserving Law.pull_apply)
open Stress.Multiple.Expansion.Window (Block)
open QFTInfra.Field.CorrelationFunction
open Matrix

variable {N m : ℕ} {L : Fin m → ℕ} (b : ∀ i, Fin (L i) → Block)
    (q : ∀ i, ∀ j : Fin (L i), (Fin (b i j).n → ℝ) → ℝ) (J : Fin N → ∀ i, Fin (L i)) (κ : ℝ)

/-- A reading of one cube, or its reflected copy. -/
abbrev Place : Type := Bool × Σ i, Σ j : Fin (L i), Fin (b i j).n

def label (p : Place b) : Fin 2 := (b p.2.1 p.2.2.1).l p.2.2.2

def window (p : Place b) : RealTest :=
  if p.1 then flipTest 0 ((b p.2.1 p.2.2.1).f p.2.2.2) else (b p.2.1 p.2.2.1).f p.2.2.2

def order : Place b ≃ Fin (Fintype.card (Place b)) := Fintype.equivFin _

/-- All readings in one block. -/
def big : Block :=
  ⟨Fintype.card (Place b), fun x => label b ((order b).symm x), fun x => window b ((order b).symm x)⟩

def probe (p : Place b) : SpinTest 2 := componentTest (N := 2) (label b p) (window b p)

theorem big_tests (x : Fin (big b).n) : (big b).tests x = probe b ((order b).symm x) := rfl

theorem order_test (p : Place b) : (big b).tests (order b p) = probe b p :=
  congrArg (probe b) ((order b).symm_apply_apply p)

theorem probe_first (i : Fin m) (j : Fin (L i)) (l : Fin (b i j).n) :
    probe b (false, ⟨i, j, l⟩) = (b i j).tests l := rfl

theorem probe_flip (s : Bool) (p) (y : Point 2) : probe b (!s, p) y = probe b (s, p) (flip 0 y) := by
  have h : window b (!s, p) y = window b (s, p) (flip 0 y) := by
    cases s
    · rfl
    · change (b p.1 p.2.1).f p.2.2 y = (b p.1 p.2.1).f p.2.2 (flip 0 (flip 0 y))
      rw [Unique.flip_flip]
  rw [probe, probe]
  erw [componentTest_apply, componentTest_apply]
  rw [h]
  rfl

/-- A finite sum of products of functions of the readings. -/
def sums (w : ∀ i, ∀ j : Fin (L i), Fin (b i j).n → ℝ) : ℝ := ∑ t, ∏ i, q i (J t i) (w i (J t i))

/-- The average with the reflected copy. -/
def symmetric (u : Fin (big b).n → ℝ) : ℝ :=
  κ / 2 * (sums b q J (fun i j l => u (order b (false, ⟨i, j, l⟩))) +
    sums b q J (fun i j l => u (order b (true, ⟨i, j, l⟩))))

theorem symmetric_eval (φ : SpinTest 2 → ℝ) :
    symmetric b q J κ (fun x => φ ((big b).tests x)) =
      κ / 2 * (sums b q J (fun i j l => φ (probe b (false, ⟨i, j, l⟩))) +
        sums b q J (fun i j l => φ (probe b (true, ⟨i, j, l⟩)))) := by
  simp only [symmetric, order_test]

variable {b q}

theorem symmetric_continuous (hq : ∀ i j, Continuous (q i j)) : Continuous (symmetric b q J κ) := by
  unfold symmetric sums
  refine continuous_const.mul (Continuous.add ?_ ?_) <;>
  · refine continuous_finsetSum _ fun t _ => continuous_finsetProd _ fun i _ => ?_
    exact (hq i (J t i)).comp (continuous_pi fun l => continuous_apply _)

theorem sums_bound (hb : ∀ i j x, |q i j x| ≤ 1) (w) : |sums b q J w| ≤ N := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => ?_).trans_eq
    (by simp : ∑ _t : Fin N, (1 : ℝ) = N))
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hb i _ _

theorem symmetric_bound (hκ : 0 ≤ κ) (hb : ∀ i j x, |q i j x| ≤ 1) (u) :
    |symmetric b q J κ u| ≤ κ * N := by
  have h₁ := sums_bound J hb fun i j l => u (order b (false, ⟨i, j, l⟩))
  have h₂ := sums_bound J hb fun i j l => u (order b (true, ⟨i, j, l⟩))
  rw [symmetric, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ / 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by positivity)).trans_eq (by ring)

theorem big_within {r : ℝ} {c : Fin m → Point 2} {e : Equiv.Perm (Fin m)}
    (he : ∀ i, c (e i) = flip 0 (c i))
    (hb : ∀ i j, Within {y | ‖y - c i‖ < 4 * r} (b i j)) : Within (blocks r c) (big b) := by
  intro x
  let p := (order b).symm x
  change HasCompactSupport ⇑(window b p) ∧ tsupport ⇑(window b p) ⊆ blocks r c
  obtain ⟨s, i, j, l⟩ := p
  obtain ⟨h₁, h₂⟩ := hb i j l
  cases s
  · exact ⟨h₁, fun y hy => Set.mem_iUnion.mpr ⟨i, h₂ hy⟩⟩
  · refine ⟨flipTest_compact 0 h₁, fun y hy => Set.mem_iUnion.mpr ⟨e i, ?_⟩⟩
    have h : ‖flip 0 y - c i‖ < 4 * r := h₂ (flipTest_support 0 _ hy)
    change ‖y - c (e i)‖ < 4 * r
    rw [he]
    refine lt_of_le_of_lt ?_ h
    have hh := Layer.flip_norm (flip 0 y) (c i)
    rwa [Unique.flip_flip] at hh

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem reading_measurable (a : Block) : Measurable fun ω : Field 2 => fun x => ω (a.tests x) :=
  Measurable.of_eval fun x => (continuous_eval_const (a.tests x)).measurable

theorem symmetric_memLp (μ : FieldLaw 2) (hq : ∀ i j, Continuous (q i j)) (hκ : 0 ≤ κ)
    (hb : ∀ i j x, |q i j x| ≤ 1) :
    MemLp (fun ω => symmetric b q J κ fun x => ω ((big b).tests x)) 2 μ.toMeasure :=
  MemLp.of_bound ((symmetric_continuous J κ hq).measurable.comp
    (reading_measurable (big b))).aestronglyMeasurable (κ * N)
    (.of_forall fun _ => symmetric_bound J κ hκ hb _)

/-- The reflection exchanges the readings with their copies. -/
theorem symmetric_even (hm : Scaling.FirstZero.RegularLaw μ) (hw : Reconstructs μ M W) {G : Space μ}
    (hG : ⇑G =ᵐ[μ.toMeasure] fun ω => symmetric b q J κ fun x => ω ((big b).tests x)) :
    mirrorSpace hm hw 0 G = G := by
  have hp := Law.motion_preserving 0 (flipMatrix 0) (flipMatrix_orthogonal 0) hm hw
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving G hp, hp.quasiMeasurePreserving.ae hG, hG]
    with ω h₁ h₂ h₃
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  have hf (s : Bool) (p) : Law.motion 0 (flipMatrix 0) (flipMatrix_orthogonal 0) ω (probe b (s, p)) =
      ω (probe b (!s, p)) := by
    refine congrArg ω (SchwartzMap.ext fun y => ?_)
    change Stress.Shear.Net.Law.pull 0 (flipMatrix 0)ᵀ _ (probe b (s, p)) y = _
    rw [Law.pull_apply, sub_zero, add_zero, flipMatrix_symm, flipMatrix_mulVec, probe_flip]
  rw [symmetric_eval b q J κ fun f => Law.motion 0 (flipMatrix 0) (flipMatrix_orthogonal 0) ω f,
    symmetric_eval b q J κ fun f => ω f]
  simp only [hf, Bool.not_false, Bool.not_true]
  rw [add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
