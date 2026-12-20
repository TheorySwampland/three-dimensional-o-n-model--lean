module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCross
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.WardVariation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.PlaneGenerator

/-! A local, simultaneous rotation of the sites on one side of a
finite cut gives exactly one current per crossing bond. This is
continuity/cut.md (6) in the infinite-volume Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Infrared
open scoped InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β : ℝ} {S : Finset Site} {a b : Site}

def speed (S : Finset Site) : Site →₀ ℝ := Finsupp.indicator S fun _ _ => 1

theorem speed_apply (S : Finset Site) (x : Site) :
    speed S x = if x ∈ S then 1 else 0 := by simp [speed,Finsupp.indicator_apply]

theorem speed_support (S : Finset Site) : (speed S).support = S := by
  ext x
  simp [Finsupp.mem_support_iff,speed_apply]

def crossing (S : Finset Site) : Finset LatticeBond :=
  (incidentBonds S).filter fun e => difference (speed S) e ≠ 0

theorem mem_crossing {e : LatticeBond} : e ∈ crossing S ↔
    (e.1 ∈ S ∧ target e ∉ S) ∨ (e.1 ∉ S ∧ target e ∈ S) := by
  simp only [crossing,Finset.mem_filter,mem_incident,difference,speed_apply]
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : target e ∈ S <;> simp [h1,h2]

theorem abs_difference_crossing {e : LatticeBond} (he : e ∈ crossing S) :
    |difference (speed S) e| = 1 := by
  rcases mem_crossing.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [difference,speed_apply,h1,h2]

def generator (i j : Fin N) : Generator N :=
  planeGenerator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem generator_first (h : i ≠ j) (s : SpinSpace N) : (generator i j).op s i = s j := by
  simp [generator,planeGenerator_apply,EuclideanSpace.inner_single_left,h]

theorem generator_current (i j : Fin N) (x y : Site) (σ : SpinConfiguration N) :
    ⟪(σ x).val,(generator i j).op (σ y).val⟫_ℝ = current i j x y σ := by
  simp [generator,planeGenerator_apply,inner_sub_right,real_inner_smul_right,
    EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left,current,cross,mul_comm]

theorem hasDerivAt_cross (h : i ≠ j) (ha : a ∈ S) (hb : b ∉ S)
    (t : ℝ) (σ : SpinConfiguration N) :
    HasDerivAt (fun r => cross i j a b (flow (generator i j) (speed S) r σ))
      (cross j j a b (flow (generator i j) (speed S) t σ)) t := by
  have hu (x : Site) (k : Fin N) := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_flow (generator i j) (speed S) t σ x)
  refine ((hu a i).mul (hu b j)).congr_deriv ?_
  simp only [Function.comp_apply,speed_apply,ite_eq_left ha,ite_eq_right hb,
    one_smul,zero_smul,map_zero,mul_zero,add_zero]
  exact congrArg (· * (flow (generator i j) (speed S) t σ b).val j) (generator_first h _)

theorem ward (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hs : IsSpinSymmetric ν) (h : i ≠ j) (ha : a ∈ S) (hb : b ∉ S) :
    spinTwoPoint ν (b-a) / (N:ℝ) =
      β * ∑ e ∈ crossing S, difference (speed S) e *
        ∫ σ, cross i j a b σ * current i j e.1 (target e) σ ∂ν.toMeasure := by
  have hw := gibbs_variation hg (generator i j) (speed S)
    (continuous_cross i j a b) (continuous_cross j j a b) (hasDerivAt_cross h ha hb)
  rw [← hs.coordinate_pair ht j a b,← show cross j j a b =
    (fun σ : SpinConfiguration N => (σ a).val j * (σ b).val j) from rfl,hw]
  congr 1
  let X (e : LatticeBond) (σ : SpinConfiguration N) :=
    difference (speed S) e * (cross i j a b σ * current i j e.1 (target e) σ)
  have hi (e : LatticeBond) : Integrable (X e) ν.toMeasure :=
    (((continuous_cross i j a b).mul (continuous_current i j e.1 (target e))).const_mul _
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : cross i j a b σ * score (generator i j) (speed S) σ =
      ∑ e ∈ crossing S, X e σ := by
    rw [score,speed_support,Finset.mul_sum,crossing,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    rw [generator_current]
    by_cases hd : difference (speed S) e = 0
    · simp [hd]
    · rw [ite_eq_left hd]
      unfold X
      ring
  simp only [he]
  rw [integral_finsetSum _ (fun e _ => hi e)]
  simp only [X,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut
end
