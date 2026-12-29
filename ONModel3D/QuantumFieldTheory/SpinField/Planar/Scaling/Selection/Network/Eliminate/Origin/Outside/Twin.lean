module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import Mathlib.Tactic.FinCases

/-! The two reflected Borel readings have the same product estimate as
their continuous counterparts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Critical StatisticalMechanics Stress.Fixed Stress.Fixed.Construction
open Stress (direction)
open Thermal.Exclusion.Detection.Mixing
open Stiffness.Markov (mirror reindex)
open QFTInfra.LatticeMaximalCorrelation (axisReflection signedPermutation Normal)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open Stress.Fixed.Shell.Arm (move_subset)

def twin (p : ℕ) (X : Observable) : Observable :=
  (X ∘ reindex (turn p)) * ((X ∘ reindex (turn p)) ∘ reindex (mirror 0 0))

theorem twin_bounded (p : ℕ) {X : Observable} (hX : IsBoundedObservable X) :
    IsBoundedObservable (twin p X) :=
  (hX.reindex (turn p)).mul ((hX.reindex (turn p)).reindex (mirror 0 0))

theorem twin_nonneg (p : ℕ) {X : Observable} (hX : ∀ σ, 0 ≤ X σ) :
    ∀ σ, 0 ≤ twin p X σ :=
  fun _ => mul_nonneg (hX _) (hX _)

private def signs (i : Fin 3) : Bool := decide (i ≠ 0)

private theorem turn_zero_signed (x : Site) :
    turn 0 x = signedPermutation (Equiv.swap 0 2) (direction ∘ signs) x := by
  funext i
  fin_cases i <;> simp [turn_apply,signedPermutation,Equiv.swap_apply_def,signs,direction]

private theorem zero_box {r : ℕ} {x : Site} (hx : x ∈ box r) : turn 0 x ∈ box r := by
  rw [turn_zero_signed]
  exact (OrderedPhase.Wall.signedPermutation_stable _ _ (by
    intro i
    by_cases hi : i = 0 <;> simp [signs,direction,hi]) r x).mpr hx

private def reflectedReading (X : Observable) : Observable :=
  X ∘ reindex (mirror 2 0)

private def pairReadings (X : Observable) : Fin 2 → Observable := ![reflectedReading X,X]

private theorem pair_support {X : Observable} {r : ℕ} (hX : DependsOn X (box r : Set Site))
    (i : Fin 2) : DependsOn (pairReadings X i) (box r : Set Site) := by
  fin_cases i
  · intro σ τ he
    refine hX fun y hy => he (mirror 2 0 y) ?_
    let n := Normal.axis 2
    have h := (n.mirror_isometry 0).dist_eq y 0
    rw [show n.mirror 0 0 = 0 by simp, dist_zero_right, dist_zero_right] at h
    have hj : (n.mirror 0 y) ∈ box r := mem_box_norm.mpr (h.trans_le (mem_box_norm.mp hy))
    change axisReflection 2 (2*0) y ∈ box r
    simpa only [n, Normal.axis_mirror, mul_zero] using hj
  · exact hX

private theorem twin_word (p : ℕ) (X : Observable) :
    twin p X = boxWord (Purify.poles p) (pairReadings X) ∘ reindex (turn 0) := by
  have ha (x : Site) : turn p x = turn 0 (-Purify.height p + x) := by
    funext i
    fin_cases i <;> simp [turn_apply,Purify.height]
    omega
  have hb (x : Site) : mirror 0 0 (turn p x) = turn 0 (Purify.height p + mirror 2 0 x) := by
    rw [turn_mirror, ha]
    apply congrArg (turn 0)
    funext i
    change (-Purify.height p + axisReflection 2 (2*(p:ℤ)) x) i =
      (Purify.height p + axisReflection 2 (2*0) x) i
    fin_cases i <;> simp [Purify.height,axisReflection]
    omega
  funext σ
  simp only [Function.comp_apply,boxWord,Fin.prod_univ_two]
  change X (reindex (turn p) σ) * X (reindex (turn p) (reindex (mirror 0 0) σ)) =
    reflectedReading X (moveSpin (Purify.height p) (reindex (turn 0) σ)) *
      X (moveSpin (-Purify.height p) (reindex (turn 0) σ))
  rw [mul_comm]
  refine congrArg₂ (· * ·) (congrArg X (funext fun x => ?_))
    (congrArg X (funext fun x => ?_))
  · exact congrArg σ (hb x)
  · exact congrArg σ (ha x)

theorem twin_support {p r : ℕ} {X : Observable} (hX : DependsOn X (box r : Set Site))
    (hp : r ≤ p) : DependsOn (twin p X) (box (4*p) : Set Site) := by
  rw [twin_word]
  intro σ τ he
  change (∏ i : Fin 2, pairReadings X i (moveSpin (Purify.poles p i) (reindex (turn 0) σ))) =
    ∏ i : Fin 2, pairReadings X i (moveSpin (Purify.poles p i) (reindex (turn 0) τ))
  refine Finset.prod_congr rfl fun i _ => pair_support hX i fun x hx =>
    he (turn 0 (Purify.poles p i + x)) (zero_box ?_)
  exact move_subset (Purify.poles_mem p i) (by omega : p+r ≤ 4*p)
    (Finset.mem_map.mpr ⟨x,hx,rfl⟩)

theorem twin_price (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ r ≥ 2, ∀ p ≥ 16*r, ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box r : Set Site) → prediction (twin p X) (4*p) ≤ C^2 * prediction X r^2 := by
  obtain ⟨C,hC,hc⟩ := WallGate.cost_inner ht
  refine ⟨C,hC,fun r hr p hp X hX hs => ?_⟩
  have hbounded (i : Fin 2) : IsBoundedObservable (pairReadings X i) := by
    fin_cases i
    · exact hX.reindex (mirror 2 0)
    · exact hX
  have htwin := Stress.Fixed.Gap.Infinity.product_price (Purify.poles_separate (by omega) hp)
    (fun _ => by omega) (by omega : 0 < 4*p) (Purify.poles_cover hp) hC (fun _ => hc _ hr)
    hbounded (pair_support hs)
  have hrot (Y : Observable) : prediction (Y ∘ reindex (turn 0)) (4*p) = prediction Y (4*p) := by
    change prediction (fun σ => Y (σ ∘ turn 0)) (4*p) = _
    rw [show (turn 0 : Site → Site) =
      signedPermutation (Equiv.swap 0 2) (direction ∘ signs) from funext turn_zero_signed]
    exact prediction_signedPermutation Y (4*p) (Equiv.swap 0 2) signs
  have href : prediction (reflectedReading X) r = prediction X r := by
    change prediction (fun σ => X (σ ∘ axisReflection 2 (2*0))) r = _
    rw [mul_zero, ← Normal.axis_mirror]
    exact prediction_mirror X r (Normal.axis 2)
  rw [twin_word, hrot]
  rw [Fin.prod_univ_two] at htwin
  change _ ≤ C^2 * (prediction (reflectedReading X) r * prediction X r) at htwin
  rwa [href, ← sq] at htwin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
