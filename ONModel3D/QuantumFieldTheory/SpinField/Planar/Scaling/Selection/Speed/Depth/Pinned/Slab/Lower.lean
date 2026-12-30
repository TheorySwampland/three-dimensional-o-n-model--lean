module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Cocycle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Readings which are added along the third axis up to errors bounded in
mean square. The pairing of two of them across any gap is bounded below by
the error times the root mean square at the reference length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Critical Critical.Vacuum
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X Y : C(Ω,ℝ)} {x y : H} {L : Layer ν t H}

theorem Represents.sub (hx : Represents L X x) (hy : Represents L Y y) : Represents L (X-Y) (x-y) := by
  intro ε hε
  obtain ⟨c,h₁,h₂⟩ := hx (ε/2) (half_pos hε)
  obtain ⟨d,h₃,h₄⟩ := hy (ε/2) (half_pos hε)
  refine ⟨c-d,?_,?_⟩
  · rw [map_sub,show readSum t c - readSum t d - (X-Y) = (readSum t c - X) - (readSum t d - Y) by abel]
    exact (norm_sub_le _ _).trans (by linarith only [h₁,h₃])
  · rw [map_sub,show vecSum L c - vecSum L d - (x-y) = (vecSum L c - x) - (vecSum L d - y) by abel]
    exact (norm_sub_le _ _).trans (by linarith only [h₂,h₄])

theorem Represents.shift (hx : Represents L X x) (n : ℕ) :
    Represents L (X.comp (move (along t n))) ((L.T^n) x) := by
  let g (w : HalfWord t) := w.shift (along t n) (by simp)
  have h₁ (c : HalfWord t →₀ ℝ) : readSum t (c.mapDomain g) = (readSum t c).comp (move (along t n)) := by
    induction c using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero,map_zero]; rfl
    | add c d h h' => rw [Finsupp.mapDomain_add,map_add,map_add,h,h']; rfl
    | single w a =>
      rw [Finsupp.mapDomain_single]
      simp only [readSum,Finsupp.linearCombination_single]
      ext σ
      change a * (g w).read σ = a * w.read _
      rw [HalfWord.read_shift]
      rfl
  have h₂ (c : HalfWord t →₀ ℝ) : vecSum L (c.mapDomain g) = (L.T^n) (vecSum L c) := by
    induction c using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero,map_zero,map_zero]
    | add c d h h' => rw [Finsupp.mapDomain_add,map_add,map_add,h,h',map_add]
    | single w a =>
      rw [Finsupp.mapDomain_single]
      simp only [vecSum,Finsupp.linearCombination_single]
      rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,L.T_shift]
  intro ε hε
  obtain ⟨c,h₃,h₄⟩ := hx ε hε
  refine ⟨c.mapDomain g,?_,?_⟩
  · rw [h₁]
    refine (ContinuousMap.norm_le _ hε.le).mpr fun σ => ?_
    exact ((readSum t c - X).norm_coe_le_norm (move (along t n) σ)).trans h₃
  · rw [h₂,← map_sub]
    exact (contraction_power L.T_norm n _).trans h₄

theorem Represents.inner (hx : Represents L X x) (hy : Represents L Y y) :
    ⟪x,y⟫_ℂ = (pairing ν t X Y : ℝ) := by
  let K := ‖x‖+‖y‖+‖X‖+‖Y‖+2
  have hK : 0 < K := by positivity
  have key (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1) : ‖⟪x,y⟫_ℂ - (pairing ν t X Y : ℝ)‖ ≤ ε * K := by
    obtain ⟨c,h₁,h₂⟩ := hx ε hε
    obtain ⟨d,h₃,h₄⟩ := hy ε hε
    let u := vecSum L c - x
    let v := vecSum L d - y
    let U := readSum t c - X
    let V := readSum t d - Y
    have e₁ : ⟪vecSum L c,vecSum L d⟫_ℂ = ⟪x,y⟫_ℂ + ⟪u,y⟫_ℂ + ⟪x,v⟫_ℂ + ⟪u,v⟫_ℂ := by
      simp only [u,v,inner_sub_left,inner_sub_right]
      ring
    have e₂ : pairing ν t (readSum t c) (readSum t d) =
        pairing ν t X Y + pairing ν t U Y + pairing ν t X V + pairing ν t U V := by
      rw [show readSum t c = X+U by simp [U],show readSum t d = Y+V by simp [V],
        pairing_add_left,pairing_add_right,pairing_add_right]
      ring
    have h := inner_vecSum L c d
    rw [e₁,e₂] at h
    push_cast at h
    have e : ⟪x,y⟫_ℂ - (pairing ν t X Y : ℝ) = ((pairing ν t U Y + pairing ν t X V + pairing ν t U V : ℝ) : ℂ) -
        (⟪u,y⟫_ℂ + ⟪x,v⟫_ℂ + ⟪u,v⟫_ℂ) := by
      push_cast
      linear_combination h
    rw [e]
    have b₁ := (norm_inner_le_norm (𝕜 := ℂ) u y).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg y))
    have b₂ := (norm_inner_le_norm (𝕜 := ℂ) x v).trans (mul_le_mul_of_nonneg_left h₄ (norm_nonneg x))
    have b₃ := (norm_inner_le_norm (𝕜 := ℂ) u v).trans (mul_le_mul h₂ h₄ (norm_nonneg _) hε.le)
    have b₄ := (pairing_le (ν := ν) (t := t) U Y).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg Y))
    have b₅ := (pairing_le (ν := ν) (t := t) X V).trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg X))
    have b₆ := (pairing_le (ν := ν) (t := t) U V).trans (mul_le_mul h₁ h₃ (norm_nonneg _) hε.le)
    have hs : ε*ε ≤ ε := mul_le_of_le_one_left hε.le h1
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    have a₁ := abs_add_three (pairing ν t U Y) (pairing ν t X V) (pairing ν t U V)
    have a₂ := norm_add₃_le (a := ⟪u,y⟫_ℂ) (b := ⟪x,v⟫_ℂ) (c := ⟪u,v⟫_ℂ)
    have hk : ε*K = ε*‖y‖ + ‖x‖*ε + ε*‖Y‖ + ‖X‖*ε + 2*ε := by unfold K; ring
    linarith only [a₁,a₂,b₁,b₂,b₃,b₄,b₅,b₆,hs,hk]
  by_contra hn
  have hp : 0 < ‖⟪x,y⟫_ℂ - (pairing ν t X Y : ℝ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let r := ‖⟪x,y⟫_ℂ - (pairing ν t X Y : ℝ)‖
  have h := key (min 1 (r/(2*K))) (lt_min one_pos (div_pos hp (by positivity))) (min_le_left _ _)
  have h' : min 1 (r/(2*K)) * K ≤ r/2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le).trans_eq ?_
    field_simp
  change r ≤ _ at h
  change 0 < r at hp
  linarith only [h,h',hp]

/-- The square of the reflection norm is at most the mean square. -/
theorem pairing_self_le (hν : IsFreeBoundaryState betaChi ν) (X : C(Ω,ℝ)) :
    pairing ν t X X ≤ ∫ σ, X σ^2 ∂ν.toMeasure := by
  have hr := (Threshold.reflected hν).1
  have hm := HasCubicSymmetry.axis hr.cubic hr.stationary t 0
  let Z : C(Ω,ℝ) := X^2
  have he := integral_map hm.aemeasurable (Z.continuous.comp (turn t).continuous).aestronglyMeasurable (μ := ν.toMeasure)
  have hs : (∫ σ, X (turn t σ)^2 ∂ν.toMeasure) = ∫ σ, X σ^2 ∂ν.toMeasure := by
    have h := integral_map hm.aemeasurable Z.continuous.aestronglyMeasurable (μ := ν.toMeasure)
    rw [hm.map_eq] at h
    exact h.symm
  have h₁ : Integrable (fun σ => X (turn t σ)^2) ν.toMeasure := integrable_map (Z.comp (turn t)) ν
  have h₂ : Integrable (fun σ => X σ^2) ν.toMeasure := integrable_map Z ν
  have h := integral_mono (integrable_pair X X ν t) ((h₁.add h₂).div_const 2) fun σ => by
    change X (turn t σ) * X σ ≤ (X (turn t σ)^2 + X σ^2)/2
    linarith only [sq_nonneg (X (turn t σ) - X σ)]
  refine h.trans_eq ?_
  rw [integral_div,integral_add' h₁ h₂,hs]
  ring

/-- Root mean square. -/
def size (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) : ℝ := Real.sqrt (∫ σ, X σ^2 ∂ν.toMeasure)

theorem Represents.norm_le (hν : IsFreeBoundaryState betaChi ν) (hx : Represents L X x) : ‖x‖ ≤ size ν X := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hx.inner hx] at h
  exact (show pairing ν t X X = ‖x‖^2 from h).symm.trans_le (pairing_self_le hν X)

theorem cocycle_lower (hν : IsFreeBoundaryState betaChi ν) {s : ℕ} (hs : 1 ≤ s) {F : ℕ → C(Ω,ℝ)}
    (hF : ∀ l ≤ 4*s, Half t (F l)) {E : ℝ}
    (hE : ∀ a b, a+b ≤ 4*s → size ν (F (a+b) - F a - (F b).comp (move (along t a))) ≤ E)
    {a b : ℕ} (ha : a ≤ 4*s) (hb : b ≤ 4*s) (h : ℕ) :
    -(56 * E * (size ν (F s) + E)) ≤ pairing ν t (F a) ((F b).comp (move (along t h))) := by
  let L := Lattice.layer hν t
  have hv (l : ℕ) : ∃ x, l ≤ 4*s → Represents L (F l) x := by
    by_cases hl : l ≤ 4*s
    · obtain ⟨x,hx⟩ := exists_represents L (hF l hl)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hl h).elim⟩
  choose v hv using hv
  have he : 0 ≤ E := (Real.sqrt_nonneg _).trans (hE 0 0 (Nat.zero_le _))
  have key := pair_lower L.T_positive L.T_norm hs (v := v) (E := E) (fun a b hab =>
    ((((hv _ hab).sub (hv a (by omega))).sub ((hv b (by omega)).shift a)).norm_le hν).trans (hE a b hab)) ha hb h
  rw [(hv a ha).inner ((hv b hb).shift h)] at key
  refine le_trans (neg_le_neg ?_) key
  exact mul_le_mul_of_nonneg_left (add_le_add ((hv s (by omega)).norm_le hν) le_rfl) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab
