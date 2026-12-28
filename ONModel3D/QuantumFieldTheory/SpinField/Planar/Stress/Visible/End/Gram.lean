module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-! The radial scalar product of magnetic windows is the ordinary
expectation with one family inverted. The change of variables for
each inner leg uses its support away from the inversion pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (Space Good state inner_state)
open FirstZero.Ball (integrate pull weight_cancel)

namespace Block

def vector (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a : Block) : Space G Δ :=
  window G Δ a.l a.f

def valid (a : Block) : Prop := Valid a.f

theorem valid.good {a : Block} (h : a.valid) : a.good :=
  good_of h.compact (fun i hi => (h.inside i 0 hi).1 rfl)

private theorem state_pair (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {a b : Block} {x : Config 2 a.n} {y : Config 2 b.n} (hx : Good x) (hy : Good y) :
    ⟪state (magneticExtension K) Δ a.l x, state (magneticExtension K) Δ b.l y⟫_ℝ =
      pull Δ (fun u : Config 2 a.n =>
        K (a.n+b.n) (Fin.append a.l b.l) (Fin.append u y)) x := by
  rw [inner_state hc a.l hx b.l hy, Insertion.Radial.pairing, Insertion.Radial.spin,
    magneticExtension_spin, pull, eq_inv_of_mul_eq_one_left (weight_cancel Δ hx.2.1)]
  rfl

theorem gram (hm : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ)) {a b : Block}
    (ha : a.valid) (hb : b.valid) :
    ⟪vector (magneticExtension K) Δ a, vector (magneticExtension K) Δ b⟫_ℝ =
      mixedMoment μ ((a.invert Δ).join b).tests := by
  rw [moment_join hm (ha.good.invert Δ).compact hb.compact,
    vector, vector, inner_window hc b.l hb]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (∏ i, b.f i (y i)) = 0
  · simp only [hy, zero_mul]
  have hby : Good y := Valid.good hb fun i =>
    subset_tsupport _ (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _)))
  refine congrArg ((∏ i, b.f i (y i)) * ·) ?_
  rw [window_inner hc a.l ha]
  refine Eq.trans ?_ ((kelvin_acts Δ).integrate_pull
    (fun x : Config 2 a.n => K (a.n + b.n) (Fin.append a.l b.l) (Fin.append x y))
    a.f ha.good).symm
  unfold integrate
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : (∏ i, a.f i (x i)) = 0
  · simp only [hx, zero_mul, mul_zero]
  have hax : Good x := Valid.good ha fun i =>
    subset_tsupport _ (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _)))
  rw [state_pair hc (a := a) (b := b) hax hby, mul_comm]

end Block

namespace Table

def valid (A : Table ι) : Prop := ∀ i, (A.term i).valid

theorem valid.good {A : Table ι} (ha : A.valid) : A.good :=
  fun i => (ha i).good

theorem ofWords_valid (w : ι → Word) (c : ι → ℝ) : (ofWords w c).valid :=
  fun i => (w i).valid

variable [Fintype ι] [Fintype κ]

def vector (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (A : Table ι) : Space G Δ :=
  ∑ i, A.coeff i • Block.vector G Δ (A.term i)

theorem vector_mul (A : Table ι) (u : ℝ) :
    vector G Δ (A.mul u) = u • vector G Δ A := by
  simp only [vector, mul, Finset.smul_sum, mul_smul]

theorem vector_ofWords (w : ι → Word) (c : ι → ℝ) :
    vector G Δ (ofWords w c) = ∑ i, c i • Word.vector G Δ (w i) := rfl

theorem gram (hw : WardMoments μ) (hm : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {A : Table ι} {B : Table κ} (ha : A.valid) (hb : B.valid) :
    ⟪vector (magneticExtension K) Δ A, vector (magneticExtension K) Δ B⟫_ℝ =
      ∫ φ, (A.invert Δ).value φ * B.value φ ∂μ.toMeasure := by
  simp_rw [← value_join]
  rw [expectation hw]
  simp only [vector, sum_inner, join, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, Block.gram hm hc (ha i) (hb j), ← mul_assoc]
  rfl

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
