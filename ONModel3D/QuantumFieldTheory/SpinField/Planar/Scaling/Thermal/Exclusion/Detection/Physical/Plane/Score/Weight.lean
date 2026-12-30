module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Fraction

/-! For a face score, compare its prediction on the thick
table to the prediction after refreshing the hole. A continuous
cutoff controls the cost on each of the two reference laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

def gate (a b x y : ℝ) := max 0 (min 1 (1 + (a*y-x)/b))

theorem gate_bounds (a b x y : ℝ) : gate a b x y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem gate_keep {x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : x * gate a b x y ≤ a*y + b := by
  rcases le_total x (a*y+b) with h|h
  · exact (mul_le_of_le_one_right hx (gate_bounds ..).2).trans h
  have hu : 1 + (a*y-x)/b ≤ 0 :=
    by
      have he : (a*y-x)/b ≤ -1 := (div_le_iff₀ hb).mpr (by linarith)
      linarith
  rw [gate,max_eq_left ((min_le_right _ _).trans hu),mul_zero]
  positivity

theorem gate_drop {x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : a*(y * (1-gate a b x y)) ≤ x := by
  rcases le_total x (a*y) with h|h
  · rw [gate,min_eq_left (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) hb.le)),
      max_eq_right zero_le_one,sub_self,mul_zero,mul_zero]
    exact hx
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg ha.le hy)
    (sub_le_self _ (gate_bounds ..).1)).trans h

variable {E F G K : Set Site} {U V : Reading}

def weight (a b : ℝ) (G K : Set Site) (U : Reading) : Reading :=
  fun σ => gate a b (predictOld G U σ) (predictOld G (predictOld K U) σ)

theorem weight_valid (a b : ℝ) (G K : Set Site) (hx : Valid U) :
    Valid (weight a b G K U) := by
  have h₁ := (predictOld_valid G hx).1
  have h₂ := (predictOld_valid G (predictOld_valid K hx)).1
  refine ⟨?_,fun _ => gate_bounds ..⟩
  exact measurable_const.max (measurable_const.min
    (measurable_const.add (((measurable_const.mul h₂).sub h₁).div_const b)))

theorem weight_on (a b : ℝ) (G K : Set Site) (U : Reading) :
    DependsOn (weight a b G K U) G :=
  fun _ _ hs => congrArg₂ (gate a b) (predictOld_on _ _ hs) (predictOld_on _ _ hs)

theorem mean_prediction (G : Set Site) (hx : Valid U) :
    (∫ σ, predictOld G U σ ∂vacuum) = ∫ σ, U σ ∂vacuum := by
  have hv : Valid (fun _ => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  simpa only [mul_one] using inner_predict (D := G) hx hv (fun _ _ _ => rfl)

theorem weight_keep (ha : 0 < a) (hb : 0 < b) (G K : Set Site) (hx : Valid U) :
    (∫ σ, U σ * weight a b G K U σ ∂vacuum) ≤ a * (∫ σ, U σ ∂vacuum) + b := by
  have hp := predictOld_valid G hx
  have hq := predictOld_valid G (predictOld_valid K hx)
  have hz := weight_valid a b G K hx
  have hi := integral_mono ((hp.mul hz).int vacuum)
    (((hq.int vacuum).const_mul a).add (integrable_const b))
    (fun σ => gate_keep ha hb (hp.2 σ).1 (hq.2 σ).1)
  rw [integral_add' ((hq.int vacuum).const_mul a) (integrable_const b),
    integral_const_mul,integral_const,probReal_univ,one_smul,mean_prediction G (predictOld_valid K hx),
    mean_prediction K hx,inner_predict hx hz (weight_on ..)] at hi
  exact hi

theorem weight_drop (ha : 0 < a) (hb : 0 < b)
    (he : E ∩ F ⊆ K) (hg : G ⊆ F)
    (hx : Valid U) (hy : Valid V) (hs : DependsOn U E) (ht : DependsOn V G) :
    a * (∫ σ, U σ * (V σ * (1-weight a b G K U σ)) ∂replaced F K) ≤
      ∫ σ, U σ * V σ ∂vacuum := by
  have hp := predictOld_valid G hx
  have hq := predictOld_valid G (predictOld_valid K hx)
  have hz := weight_valid a b G K hx
  have hv := hy.mul hz.complement
  have hd : DependsOn (fun σ => V σ * (1-weight a b G K U σ)) G :=
    fun _ _ he => congrArg₂ (· * ·) (ht he) (congrArg (1-·) (weight_on _ _ _ _ _ he))
  rw [retained_product he hx hv hs (hd.mono hg),← inner_predict (predictOld_valid K hx) hv hd,
    ← inner_predict hx hy ht,← integral_const_mul]
  refine integral_mono (((hq.mul hv).int vacuum).const_mul a) ((hp.mul hy).int vacuum) fun σ => ?_
  dsimp only
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (gate_drop ha hb (hp.2 σ).1 (hq.2 σ).1) (hy.2 σ).1)
  unfold weight
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
