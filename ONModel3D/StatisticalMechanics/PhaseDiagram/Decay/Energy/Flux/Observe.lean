module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.FallCauchy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis

/-! A complex observable of charge one as two centred real observables,
reconnect/prefix.md, section 利用通量的正矩阵. The kernels `own`, `signal` and the
ordinary two-point function are sums of two covariances, and the six reflected
squares of an observable bound those of its even part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState Normal)
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection
open Ratio (IsLocal evenPart turn echo sixfold own signal)
open scoped ComplexConjugate

local notation "move" => QFTInfra.LatticeMaximalCorrelation.translate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {U V W : SpinConfiguration N → ℂ} {r : ℕ}

/-- The real and the imaginary part. -/
def part (V : SpinConfiguration N → ℂ) (c : Fin 2) (σ : SpinConfiguration N) : ℝ :=
  if c = 0 then (V σ).re else (V σ).im

/-- The planar spin at the origin. -/
def spin (i j : Fin N) (σ : SpinConfiguration N) : ℂ := coord i j (σ 0)

theorem turn_continuous : Continuous fun σ : SpinConfiguration N => σ ∘ turn :=
  continuous_pi fun x => continuous_apply (turn x)

theorem turn_twice (x : Site) : turn (turn x) = x := by
  simp [turn]

theorem turn_preserving (hr : IsReflectionPositiveState ν.toMeasure) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ turn) ν.toMeasure ν.toMeasure := by
  have h1 := hr.cubic (.refl _) (fun k => if k = 0 then -1 else 1)
    (by intro k; by_cases h : k = 0 <;> simp [h])
  have h2 : (turn : Site → Site) = QFTInfra.LatticeMaximalCorrelation.signedPermutation
      (.refl _) (fun k => if k = 0 then -1 else 1) := by
    funext x k
    by_cases h : k = 0
    · subst h; simp [turn,QFTInfra.LatticeMaximalCorrelation.signedPermutation]
    · simp [turn,QFTInfra.LatticeMaximalCorrelation.signedPermutation,h]
  rw [h2]
  exact h1

theorem turn_box {x : Site} (hx : x ∈ box r) : turn x ∈ box r := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc] at hx ⊢
  intro k
  by_cases h : k = 0
  · subst h
    have := hx 0
    simp only [turn,Function.update_self]
    omega
  · simpa [turn,h] using hx k

theorem even_local (hU : IsLocal i j U r) : IsLocal i j (evenPart U) r where
  continuous := (hU.continuous.add (hU.continuous.comp turn_continuous)).div_const 2
  locality σ τ h := by
    rw [evenPart,evenPart,hU.locality σ τ h,hU.locality (σ ∘ turn) (τ ∘ turn)
      fun x hx => h (turn_box hx)]
  charge h s σ := by
    have h1 : Critical.rotate (Critical.planeRotation h s) σ ∘ turn =
        Critical.rotate (Critical.planeRotation h s) (σ ∘ turn) := rfl
    rw [evenPart,evenPart,hU.charge h,h1,hU.charge h]
    ring

theorem even_even (U : SpinConfiguration N → ℂ) (σ : SpinConfiguration N) :
    evenPart U (σ ∘ turn) = evenPart U σ := by
  have h : (σ ∘ turn) ∘ turn = σ := funext fun x => congrArg σ (turn_twice x)
  rw [evenPart,evenPart,h,add_comm]

theorem spin_local (r : ℕ) : IsLocal i j (spin i j) r where
  continuous := (continuous_coord i j).comp (continuous_apply 0)
  locality σ τ h := by
    rw [spin,spin,h (Finset.mem_coe.mpr (Radial.mem_box_iff.mpr (by simp)))]
  charge h s σ := Critical.AngularCharge.coord_rotation h s (σ 0)

theorem spin_even (σ : SpinConfiguration N) : spin i j (σ ∘ turn) = spin i j σ := by
  simp [spin,turn]

theorem part_continuous (hV : Continuous V) (c : Fin 2) : Continuous (part V c) := by
  unfold part
  split_ifs
  · exact Complex.continuous_re.comp hV
  · exact Complex.continuous_im.comp hV

theorem part_box (hV : IsLocal i j V r) (c : Fin 2) :
    IsLocalL2 ν.toMeasure (box r : Set Site) (part V c) := by
  have hc := part_continuous hV.continuous c
  refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),fun σ τ h => ?_⟩
  have h1 := hV.locality σ τ h
  simp only [part,h1]

theorem box_ball : (box r : Set Site) ⊆ Metric.closedBall 0 r := by
  intro x hx
  simp only [box,Fintype.coe_piFinset,Set.mem_pi,Finset.coe_Icc,Set.mem_Icc,Set.mem_univ,
    true_implies] at hx
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)]
  intro k
  rw [Int.norm_eq_abs]
  exact_mod_cast abs_le.mpr (hx k)

theorem part_ball (hV : IsLocal i j V r) (c : Fin 2) :
    IsLocalL2 ν.toMeasure (Metric.closedBall 0 r) (part V c) := (part_box hV c).mono box_ball

theorem part_even (hV : ∀ σ, V (σ ∘ turn) = V σ) (c : Fin 2) (σ : SpinConfiguration N) :
    part V c (σ ∘ turn) = part V c σ := by simp only [part,hV]

/-- One unit of charge is centred. -/
theorem part_mean (hs : Critical.IsSpinSymmetric ν) (hij : i ≠ j) (hV : IsLocal i j V r)
    (c : Fin 2) : ∫ σ, part V c σ ∂ν.toMeasure = 0 := by
  have hm := hs (Critical.planeRotation hij Real.pi)
  have hc := part_continuous hV.continuous c
  have h1 := integral_map hm.aemeasurable hc.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hm.map_eq] at h1
  have h2 (σ : SpinConfiguration N) :
      part V c (Critical.rotate (Critical.planeRotation hij Real.pi) σ) = -part V c σ := by
    have h3 := hV.charge hij Real.pi σ
    rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I] at h3
    simp only [part,h3]
    split_ifs <;> simp
  simp only [h2,integral_neg] at h1
  linarith

theorem translate_continuous (x : Site) :
    Continuous fun σ : SpinConfiguration N => move x σ :=
  continuous_pi fun y => continuous_apply (x+y)

/-- The mean of two observables of charge one is a sum of two covariances. -/
theorem mean_cross (hs : Critical.IsSpinSymmetric ν) (hij : i ≠ j) (hV : IsLocal i j V r)
    (hW : IsLocal i j W r) (x : Site) :
    ∫ σ, (V σ * conj (W (move x σ))).re ∂ν.toMeasure =
      cross ν.toMeasure (part V) (part W) x := by
  have hint (f : SpinConfiguration N → ℝ) (hf : Continuous f) : Integrable f ν.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hW' (c : Fin 2) : Continuous fun σ => part W c (move x σ) :=
    (part_continuous hW.continuous c).comp (translate_continuous x)
  have h1 (c : Fin 2) : covariance (part V c)
      (QFTInfra.LatticeMaximalCorrelation.shift x (part W c)) ν.toMeasure =
      ∫ σ, part V c σ * part W c (move x σ) ∂ν.toMeasure := by
    change covariance (part V c) (fun σ => part W c (move x σ)) ν.toMeasure = _
    rw [covariance_eq_sub ((part_continuous hV.continuous c).memLp_of_hasCompactSupport
      (.of_compactSpace _)) ((hW' c).memLp_of_hasCompactSupport (.of_compactSpace _)),
      part_mean hs hij hV,zero_mul,sub_zero]
    rfl
  simp only [cross,Fin.sum_univ_two,h1]
  refine Eq.trans ?_ (integral_add (hint _ ((part_continuous hV.continuous 0).mul (hW' 0)))
    (hint _ ((part_continuous hV.continuous 1).mul (hW' 1))))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [part,Complex.mul_re]

theorem own_cross (hs : Critical.IsSpinSymmetric ν) (hij : i ≠ j) (hU : IsLocal i j U r) :
    own ν U = cross ν.toMeasure (part (evenPart U)) (part (evenPart U)) := by
  funext y
  rw [← mean_cross hs hij (even_local hU) (even_local hU)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h : (fun x => σ (x + y)) = move y σ := funext fun x => congrArg σ (add_comm x y)
  simp only [h]

theorem signal_cross (hs : Critical.IsSpinSymmetric ν) (hij : i ≠ j) (hU : IsLocal i j U r) :
    signal i j ν U = cross ν.toMeasure (part (evenPart U)) (part (spin i j)) := by
  funext y
  rw [← mean_cross hs hij (even_local hU) (spin_local r)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [spin,QFTInfra.LatticeMaximalCorrelation.translate]

theorem charge_cross (hs : Critical.IsSpinSymmetric ν) (hij : i ≠ j) :
    charge i j 1 ν = cross ν.toMeasure (part (spin i j)) (part (spin i j)) := by
  funext y
  rw [← mean_cross hs hij (spin_local 0) (spin_local 0)]
  have hc : Continuous fun σ : SpinConfiguration N =>
      coord i j (σ 0) ^ 1 * (starRingEnd ℂ) (coord i j (σ y)) ^ 1 :=
    (((continuous_coord i j).comp (continuous_apply 0)).pow 1).mul
      ((Complex.continuous_conj.comp ((continuous_coord i j).comp (continuous_apply y))).pow 1)
  have h1 := Complex.reCLM.integral_comp_comm
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _) (μ := ν.toMeasure))
  rw [charge]
  refine h1.symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
  simp [spin,QFTInfra.LatticeMaximalCorrelation.translate]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
