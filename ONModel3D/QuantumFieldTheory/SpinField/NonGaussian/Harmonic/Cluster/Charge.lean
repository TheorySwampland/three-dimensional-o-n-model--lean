module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Real

/-! A common internal spin rotation multiplies a word by the character of its total charge. Nonneutral expectations vanish before and after taking the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open StatisticalMechanics.PhaseDiagram
variable {ι : Type} [Fintype ι]

def number : Label → ℤ
  | .plus => 1
  | .minus => -1
  | .doublePlus => 2
  | .doubleMinus => -2

def total (q : ι → Label) := ∑ i, number (q i)

theorem character (q : ι → Label) (x : ι → Site) (z : Circle) :
    product q x (fun _ => z) = z ^ total q := by
  classical
  let ev : XY.Charge Site →* Circle := ⟨⟨fun p => p (fun _ => z),rfl⟩,fun _ _ => rfl⟩
  change ev (∏ i, Label.atom (x i) (q i)) = _
  have hs (i : ι) : ev (Label.atom (x i) (q i)) = z ^ number (q i) := by
    have he : ev (XY.evaluation (x i)) = z := rfl
    cases q i <;> simp [number,Label.atom,he]
  rw [map_prod]
  simp only [hs,total]
  have he (s : Finset ι) : ∏ i ∈ s, z ^ number (q i) = z ^ ∑ i ∈ s, number (q i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
  exact he _

theorem rotate_read (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (z : Circle) (σ : SpinConfiguration 2) :
    Word.read ν R q x (Critical.rotate (XY.spinMul z) σ) =
      ((z ^ total q : Circle) : ℂ) * Word.read ν R q x σ := by
  have he : (fun i => XY.point ((Critical.rotate (XY.spinMul z) σ) i)) =
      (fun _ => z) * (fun i => XY.point (σ i)) :=
    funext fun i => XY.point_rotate z (σ i)
  rw [Word.read,Word.circle,he,map_mul,character,Circle.coe_mul,Word.read,Word.circle,mul_div_assoc]

theorem unbalanced (hν : IsFreeBoundaryState betaChi ν) {q : ι → Label}
    (hq : total q ≠ 0) (R : ℕ) (x : ι → Site) : kernel ν R q x = 0 := by
  let z := Circle.exp (Real.pi / (total q:ℝ))
  have hz : ((z ^ total q : Circle) : ℂ) = -1 := by
    unfold z
    rw [← Circle.exp_intCast_mul,mul_div_cancel₀ _ (by exact_mod_cast hq),
      Circle.coe_exp,Complex.exp_pi_mul_I]
  have hs := (Threshold.reflected hν).2.1.integral_rotate (XY.spinMul z)
    (Complex.continuous_re.comp (Word.continuous_read ν R q x))
  simp only [Function.comp_apply,rotate_read,hz,neg_one_mul,Complex.neg_re,integral_neg] at hs
  rw [Word.kernel_eq]
  linarith only [hs]

theorem neutral [f.NeBot] (h : Limit.Joint ν η f v)
    {q : ι → Label} (hq : total q ≠ 0) {X : ι → Point 2} (hx : Function.Injective X) :
    Limit.value ν f v q X = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (h.point q hx) tendsto_const_nhds
    (.of_forall fun _ => unbalanced h.free hq _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
