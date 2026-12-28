module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Board

/-! Reduce the one-plane assertion to scalar tests of real rank-one
operators. The functions of the spin coordinates may have either
sign, although the selected finite kernel itself is nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open CenterPlane (observed condExp_eq_of_tests)
open Transfer (plane)
open Wall (Observable vacuum)
open InnerProductSpace (rankOne)
open FixedCenter.Large.Projection (lift inner_lift)
open scoped InnerProductSpace

section Linear

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (B : Extension E H)

private theorem on_products {T U : H →L[ℝ] H}
    (h : ∀ W, ProductState B.act W → ∀ v, T (W v) = U (W v)) : T = U := by
  refine ContinuousLinearMap.ext fun z =>
    closure_minimal ?_ (isClosed_eq T.continuous U.continuous) (B.total z)
  rintro x ⟨n,W,v,hW,rfl⟩
  change T (∑ i, W i (v i)) = U (∑ i, W i (v i))
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h _ (hW i) _

def Extension.linear : (E →L[ℝ] E) →ₗ[ℝ] (H →L[ℝ] H) where
  toFun := B.act
  map_add' T U := by
    refine on_products B fun W hW x => ?_
    rw [add_apply, hW T x,hW U x,hW (T + U) x,
      add_apply,map_add]
  map_smul' a T := by
    refine on_products B fun W hW x => ?_
    change B.act (a • T) (W x) = a • B.act T (W x)
    rw [hW T x,hW (a • T) x,smul_apply,map_smul]

def slot (b : Bool) (v : H) : (H →L[ℝ] H) →ₗ[ℝ] H where
  toFun T := leg b T v
  map_add' T U := by
    cases b <;> simp [leg]
  map_smul' a T := by
    cases b <;> simp [leg]

end Linear

namespace Rank

variable {h : ℕ}

abbrev Patch (h : ℕ) := ↥(square h)

def coord (h : ℕ) : C(SpinConfiguration 2,Config (Patch h)) :=
  ⟨fun σ => project h σ ∘ embed h,continuous_pi fun i => continuous_apply (embed h i).val⟩

/-- The amplitude before replacing the spins on the patch. -/
def bottom (h : ℕ) : Observable :=
  ⟨fun σ => amplitude (cube h) (energy h) (project h σ),
    (((continuous_energy h).comp (continuous_fold (cube h))).sqrt).comp
      (continuous_pi fun i => continuous_apply i.val)⟩

def element (f g : Test (Patch h)) : Observable :=
  ⟨fun σ => g (coord h σ) * ⟪lift f,lift (Square.column h σ)⟫_ℝ / bottom h σ,
    ((g.continuous.comp (coord h).continuous).mul
      (continuous_const.inner (𝕜 := ℝ) (lift.continuous.comp (Square.column h).continuous))).div
      (bottom h).continuous (fun σ => (amplitude_positive (cube h) (energy_pos h) (project h σ)).ne')⟩

variable {I : Type} [Fintype I] {K : Kernel (Patch h)} {T : Square.Map h}
  {f g : I → Test (Patch h)}

theorem action (hK : ∀ x y, K.value (x,y) = ∑ i, f i x * g i y)
    (v : Test (Patch h)) (x : Config (Patch h)) :
    K.act v x = ∑ i, f i x * ⟪lift (g i),lift v⟫_ℝ := by
  have hi (i : I) : Integrable (fun y => f i x * g i y * v y) (prior (Patch h)) :=
    ((continuous_const.mul (g i).continuous).mul v.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [Kernel.act,hK,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_lift,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => mul_assoc (f i x) (g i y) (v y))

theorem operator (hK : ∀ x y, K.value (x,y) = ∑ i, f i x * g i y) (hT : Implements K T) :
    T = ∑ i, rankOne ℝ (lift (f i)) (lift (g i)) := by
  let S := ∑ i, rankOne ℝ (lift (f i)) (lift (g i))
  refine ContinuousLinearMap.ext fun v => dense.induction_on
    (p := fun x => T x = S x) v (isClosed_eq T.continuous S.continuous) ?_
  intro u
  have he : (⟨K.act u,K.cont_act u.continuous⟩ : Test (Patch h)) =
      ∑ i, ⟪lift (g i),lift u⟫_ℝ • f i := by
    ext x
    simp only [ContinuousMap.coe_mk,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      action hK u x]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [hT u,he]
  simp only [S,map_sum,map_smul,sum_apply,InnerProductSpace.rankOne_apply]

theorem inserted (hK : ∀ x y, K.value (x,y) = ∑ i, f i x * g i y)
    (σ : SpinConfiguration 2) :
    read h (transpose K) σ = ∑ i, element (f i) (g i) σ := by
  have he (x y) : (transpose K).value (x,y) = ∑ i, g i x * f i y := by
    change K.value (y,x) = _
    rw [hK]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  change (transpose K).act (Square.column h σ) (coord h σ) / bottom h σ = _
  rw [action he,Finset.sum_div]
  rfl

theorem integral (hK : ∀ x y, K.value (x,y) = ∑ i, f i x * g i y) (F : Observable) :
    (∫ σ, read h (transpose K) σ * F σ ∂vacuum) =
      ∑ i, ∫ σ, element (f i) (g i) σ * F σ ∂vacuum := by
  simp_rw [inserted hK,Finset.sum_mul]
  exact integral_finsetSum _ fun i _ =>
    ((element (f i) (g i)).continuous.mul F.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {L : H →L[ℝ] H} (A : Transfer.Plane L) (B : Extension (Square.Space h) H)
  (b : Bool) (v : H)

/-- Linearity of the vacuum matrix elements, and their value for a
single tensor against each continuous plane multiplier. -/
def Testable : Prop :=
  (∀ T : Square.Map h, Measurable[observed 2 (plane 0)]
    (A.value (leg b (B.act T) v))) ∧
  ∀ F : Observable, DependsOn F (plane 0) → ∃ G : Square.Map h →ₗ[ℝ] ℝ,
    (∀ T, (∫ σ, A.value (leg b (B.act T) v) σ * F σ ∂vacuum) = G T) ∧
      ∀ f g : Test (Patch h), (∫ σ, element f g σ * F σ ∂vacuum) =
        G (rankOne ℝ (lift f) (lift g))

/-- It suffices to calibrate on single products of spin functions.
The map on all square operators is induced by the plane embedding. -/
theorem of_products (hm : ∀ x, Measurable[observed 2 (plane 0)] (A.value x))
    (hs : ∀ F : Observable, DependsOn F (plane 0) →
      ∃ R : H →ₗ[ℝ] ℝ, ∀ x, (∫ σ, A.value x σ * F σ ∂vacuum) = R x)
    (hp : ∀ F : Observable, DependsOn F (plane 0) → ∀ f g : Test (Patch h),
      (∫ σ, element f g σ * F σ ∂vacuum) =
        ∫ σ, A.value (leg b (B.act (rankOne ℝ (lift f) (lift g))) v) σ * F σ ∂vacuum) :
    Testable A B b v := by
  refine ⟨fun _ => hm _,fun F hF => ?_⟩
  obtain ⟨R,hR⟩ := hs F hF
  exact ⟨R.comp ((slot b v).comp B.linear),fun _ => hR _,
    fun f g => (hp F hF f g).trans (hR _)⟩

theorem initial (hp : Testable A B b v) (hf : FiniteRank K) (hT : Implements K T) :
    Stiffness.Markov.given Transfer.law (plane 0) (read h (transpose K)) =ᵐ[vacuum]
      A.value (leg b (B.act T) v) := by
  refine condExp_eq_of_tests (Wall.integrable _) ((A.mem _).integrable one_le_two)
    (hp.1 T) fun F hF => ?_
  obtain ⟨s,f,g,he⟩ := hf
  obtain ⟨G,hG,hfg⟩ := hp.2 F hF
  rw [integral he F,hG,operator he hT,map_sum]
  exact Finset.sum_congr rfl fun j _ => hfg (f j) (g j)

theorem slit (hh : 1 ≤ h) (hp : Testable A B b v) :
    ∀ T : Square.Map h, ∀ K : Kernel ↥(square h), FiniteRank K → Implements K T →
      Stiffness.Markov.given Transfer.law (plane 1) (Square.wall T) =ᵐ[vacuum]
        Transfer.atPlane 1 (A.value (L (leg b (B.act T) v))) :=
  fun _ _ hf hT => Opposite.slit A hh hT (initial A B b v hp hf hT)

end Rank
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
