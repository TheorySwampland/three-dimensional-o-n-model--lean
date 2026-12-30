module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuous readings of finitely many spins on one side of a lattice
plane are vectors of the reflection space. Time shifts of the reading act
by powers of the transfer operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab

open MeasureTheory Filter StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped InnerProductSpace Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X Y : C(Ω,ℝ)} {x y : H}

/-- Finitely many spins with nonnegative coordinate t. -/
def Half (t : Fin 3) (X : C(Ω,ℝ)) : Prop :=
  ∃ F : Finset Site, (∀ x ∈ F, 0 ≤ x t) ∧ DependsOn X (F : Set Site)

def turn (t : Fin 3) : C(Ω,Ω) := ⟨fun σ => σ ∘ axisReflection t 0,continuous_pi fun _ => continuous_apply _⟩

def move (a : Site) : C(Ω,Ω) := ⟨shift a,continuous_shift a⟩

/-- Pairing of a reading with the reflection of another one. -/
def pairing (ν : ProbabilityMeasure Ω) (t : Fin 3) (X Y : C(Ω,ℝ)) : ℝ := ∫ σ, X (turn t σ) * Y σ ∂ν.toMeasure

def word (w : HalfWord t) : C(Ω,ℝ) := ⟨w.read,w.continuous_read⟩

def readSum (t : Fin 3) : (HalfWord t →₀ ℝ) →ₗ[ℝ] C(Ω,ℝ) := Finsupp.linearCombination ℝ word

def vecSum (L : Layer ν t H) : (HalfWord t →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ L.V

theorem integrable_map (X : C(Ω,ℝ)) (ν : ProbabilityMeasure Ω) : Integrable X ν.toMeasure :=
  X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_pair (X Y : C(Ω,ℝ)) (ν : ProbabilityMeasure Ω) (t : Fin 3) :
    Integrable (fun σ => X (turn t σ) * Y σ) ν.toMeasure := integrable_map ((X.comp (turn t)) * Y) ν

theorem pairing_add_left (X X' Y : C(Ω,ℝ)) : pairing ν t (X+X') Y = pairing ν t X Y + pairing ν t X' Y := by
  rw [pairing,pairing,pairing,← integral_add (integrable_pair X Y ν t) (integrable_pair X' Y ν t)]
  exact integral_congr_ae (.of_forall fun σ => add_mul _ _ _)

theorem pairing_add_right (X Y Y' : C(Ω,ℝ)) : pairing ν t X (Y+Y') = pairing ν t X Y + pairing ν t X Y' := by
  rw [pairing,pairing,pairing,← integral_add (integrable_pair X Y ν t) (integrable_pair X Y' ν t)]
  exact integral_congr_ae (.of_forall fun σ => mul_add _ _ _)

theorem pairing_smul (a b : ℝ) (X Y : C(Ω,ℝ)) : pairing ν t (a•X) (b•Y) = a * b * pairing ν t X Y := by
  rw [pairing,pairing,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change a * X _ * (b * Y σ) = a * b * (X _ * Y σ)
  ring

theorem pairing_le (X Y : C(Ω,ℝ)) : |pairing ν t X Y| ≤ ‖X‖ * ‖Y‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (f := fun σ => X (turn t σ) * Y σ)
    (C := ‖X‖*‖Y‖) (.of_forall fun σ => by
      rw [norm_mul]
      exact mul_le_mul (X.norm_coe_le_norm _) (Y.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  rwa [probReal_univ,mul_one] at h

theorem inner_vecSum (L : Layer ν t H) (c d : HalfWord t →₀ ℝ) :
    ⟪vecSum L c,vecSum L d⟫_ℂ = (pairing ν t (readSum t c) (readSum t d) : ℝ) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,map_zero,inner_zero_left]
    simp [pairing]
  | add c c' h h' => rw [map_add,map_add,inner_add_left,h,h',pairing_add_left,Complex.ofReal_add]
  | single w a =>
    induction d using Finsupp.induction_linear with
    | zero =>
      rw [map_zero,map_zero,inner_zero_right]
      simp [pairing]
    | add d d' h h' => rw [map_add,map_add,inner_add_right,h,h',pairing_add_right,Complex.ofReal_add]
    | single z b =>
      simp only [vecSum,readSum,Finsupp.linearCombination_single]
      rw [pairing_smul,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,L.pair,Complex.conj_ofReal,
        kernel]
      push_cast
      rw [← mul_assoc]
      rfl

theorem norm_vecSum (L : Layer ν t H) (c : HalfWord t →₀ ℝ) : ‖vecSum L c‖ ≤ ‖readSum t c‖ := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (vecSum L c)
  rw [inner_vecSum] at h
  have h' : pairing ν t (readSum t c) (readSum t c) = ‖vecSum L c‖^2 := h
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← h',sq]
  exact (le_abs_self _).trans (pairing_le _ _)

/-- The vector x is the limit of the words which approach X uniformly. -/
def Represents (L : Layer ν t H) (X : C(Ω,ℝ)) (x : H) : Prop :=
  ∀ ε > 0, ∃ c, ‖readSum t c - X‖ ≤ ε ∧ ‖vecSum L c - x‖ ≤ ε

private def append (w z : HalfWord t) : HalfWord t :=
  ⟨w.letters ++ z.letters,fun a ha => (List.mem_append.mp ha).elim (w.safe a) (z.safe a)⟩

private theorem word_append (w z : HalfWord t) : word (append w z) = word w * word z := by
  ext σ
  change evaluate (w.letters ++ z.letters) σ = evaluate w.letters σ * evaluate z.letters σ
  unfold evaluate
  rw [List.map_append,List.prod_append]

private theorem one_words (t : Fin 3) : (1 : C(Ω,ℝ)) ∈ LinearMap.range (readSum t) := by
  refine ⟨Finsupp.single (HalfWord.empty t) 1,?_⟩
  simp only [readSum,Finsupp.linearCombination_single,one_smul]
  ext σ
  rfl

private theorem mul_words {t : Fin 3} (X Y : C(Ω,ℝ)) (hX : X ∈ LinearMap.range (readSum t))
    (hY : Y ∈ LinearMap.range (readSum t)) : X * Y ∈ LinearMap.range (readSum t) := by
  obtain ⟨c,rfl⟩ := hX
  obtain ⟨d,rfl⟩ := hY
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0,by rw [map_zero,zero_mul]⟩
  | add c c' h h' =>
    rw [map_add,add_mul]
    exact Submodule.add_mem _ h h'
  | single w a =>
    induction d using Finsupp.induction_linear with
    | zero => exact ⟨0,by rw [map_zero,mul_zero]⟩
    | add d d' h h' =>
      rw [map_add,mul_add]
      exact Submodule.add_mem _ h h'
    | single z b =>
      refine ⟨Finsupp.single (append w z) (a*b),?_⟩
      simp only [readSum,Finsupp.linearCombination_single,word_append]
      rw [smul_mul_smul_comm]

private def algebra (t : Fin 3) : Subalgebra ℝ C(Ω,ℝ) :=
  (LinearMap.range (readSum t)).toSubalgebra (one_words t) mul_words

theorem approximate (h : Half t X) {ε : ℝ} (hε : 0 < ε) : ∃ c, ‖readSum t c - X‖ ≤ ε := by
  obtain ⟨F,hF,hX⟩ := h
  let r : C(Ω,Pattern 2 F) := ⟨fun σ i => σ i.val,continuous_pi fun _ => continuous_apply _⟩
  let A := (algebra t).comap (ContinuousMap.compRightAlgHom ℝ ℝ r)
  have hs : A.SeparatesPoints := by
    intro η η' hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    obtain ⟨k,hk⟩ : ∃ k, (η i).val k ≠ (η' i).val k := by
      by_contra hh
      push Not at hh
      exact hi (Subtype.ext (PiLp.ext hh))
    let g : C(Pattern 2 F,ℝ) := ⟨fun ξ => (ξ i).val k,(EuclideanSpace.proj k).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply i))⟩
    refine ⟨g,⟨g,?_,rfl⟩,hk⟩
    let w : HalfWord t := ⟨[(k,i.val)],fun a ha => by
      rw [List.mem_singleton.mp ha]
      exact hF _ i.property⟩
    refine ⟨Finsupp.single w 1,?_⟩
    simp only [readSum,Finsupp.linearCombination_single,one_smul]
    ext σ
    exact mul_one _
  have ht := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hs
  obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  let σ₀ : Ω := fun _ => s₀
  let X₀ : C(Pattern 2 F,ℝ) := ⟨fun η => X (fillRegion F σ₀ η),X.continuous.comp (continuous_fill F σ₀)⟩
  have hm : X₀ ∈ A.topologicalClosure := ht ▸ Algebra.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hm ε hε
  obtain ⟨c,hc⟩ := hg
  refine ⟨c,?_⟩
  refine (ContinuousMap.norm_le _ hε.le).mpr fun σ => ?_
  have h₁ : readSum t c σ = g (r σ) := congrArg (fun f : C(Ω,ℝ) => f σ) hc
  have h₂ : X σ = X₀ (r σ) := hX fun x hx => by
    have hh : fillRegion F σ₀ (r σ) x = σ x := dite_eq_left (show x ∈ F from hx)
    exact hh.symm
  rw [ContinuousMap.sub_apply,h₁,h₂,← dist_eq_norm,dist_comm]
  exact (ContinuousMap.dist_apply_le_dist _).trans hd.le

theorem exists_represents (L : Layer ν t H) (h : Half t X) : ∃ x, Represents L X x := by
  choose c hc using fun n : ℕ => approximate h (show (0:ℝ) < 1/(n+1) by positivity)
  have hz : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd (m n : ℕ) : ‖vecSum L (c m) - vecSum L (c n)‖ ≤ 1/(m+1) + 1/(n+1) := by
    rw [← map_sub]
    refine (norm_vecSum L _).trans ?_
    rw [map_sub]
    have e : readSum t (c m) - readSum t (c n) = (readSum t (c m) - X) - (readSum t (c n) - X) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hc m) (hc n))
  have hC : CauchySeq fun n => vecSum L (c n) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hd m n).trans_lt (by linarith only [hN m hm,hN n hn])
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x,fun ε hε => ?_⟩
  obtain ⟨n,h₁,h₂⟩ := ((hz.eventually (gt_mem_nhds hε)).and
    ((tendsto_iff_norm_sub_tendsto_zero.mp hx).eventually (gt_mem_nhds hε))).exists
  exact ⟨c n,(hc n).trans h₁.le,h₂.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab
