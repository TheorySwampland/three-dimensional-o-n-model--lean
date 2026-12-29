module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.StencilLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First

/-! A translated tensor in the support of the annular derivative
has a small wall disjoint from the original letter. This estimate
uses only the two ordinary first predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory NonGaussian StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Construction.Displacement (add_mem)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Gap.Infinity (product_price)
open QFTInfra.LatticeMaximalCorrelation renaming shift → shiftReading
open Cubature (nodes)

variable {q L : ℝ} {f : Point 2 → ℝ} {n : ℕ} {b : Site}

/-- A fixed-shape scaled cutoff may be chosen separately at every width. -/
structure Annular (q L : ℝ) (f : Point 2 → ℝ) : Prop extends Window (q/2) f where
  gap : ∀ j y, coeff f j y ≠ 0 → q/100 ≤ ‖y‖
  bound : ∀ j y, q*|coeff f j y| ≤ L

def inner (q : ℝ) (n : ℕ) := ⌊q/10000*n⌋₊

theorem inner_le (h : 0 < q) (n : ℕ) :
    (inner q n:ℝ) ≤ q/10000*n := Nat.floor_le (by positivity)

theorem inner_margin (h : 0 < q) (ha : 2 ≤ inner q n) :
    ⌈q/2*n⌉₊ + 4*inner q n < ⌊q*n⌋₊ := by
  have hb := inner_le h n
  have hc : (2:ℝ) ≤ inner q n := by exact_mod_cast ha
  have hd := Nat.ceil_lt_add_one (by positivity : 0 ≤ q/2*n)
  have he := Nat.lt_floor_add_one (q*n)
  exact_mod_cast (show (⌈q/2*n⌉₊:ℝ) + 4*(inner q n:ℝ) < ⌊q*n⌋₊ by linarith only [hb,hc,hd,he])

theorem Annular.apart (h : Annular q L f) (hq : 0 < q) (hn : 0 < n)
    {j : Fin 3} (hb : coeff f j (scale n b) ≠ 0) : 20*(inner q n:ℝ) < ‖b‖ := by
  have he := scale_dist n b 0
  rw [show scale n 0 = 0 by ext; simp [scale],dist_zero_right,dist_zero_right] at he
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd := (le_div_iff₀ hN).mp ((h.gap j _ hb).trans he)
  linarith only [hd,inner_le hq n,mul_pos hq hN]

theorem two_prices (ht : Current.BoundedTwist) :
    ∃ D > (0:ℝ), ∀ (a R B : ℕ) (b : Site), 2 ≤ a → B+4*a < R →
      b ∈ box B → 20*(a:ℝ) < ‖b‖ → ∀ X Y : Probe,
      IsBoundedObservable X → IsBoundedObservable Y →
      DependsOn X (box a : Set Site) → DependsOn Y (box a : Set Site) →
      prediction (X * shiftReading b Y) R ≤ D^2*(prediction X a * prediction Y a) := by
  obtain ⟨D,hD,hc⟩ := cost_inner ht
  refine ⟨D,hD,?_⟩
  intro a R B b ha hR hb hd X Y hX hY hx hy
  let u : Fin 2 → Site := ![0,b]
  let F : Fin 2 → Probe := ![X,Y]
  have he : ApartAt u (fun _ => a) := by
    have hh : 10*((a:ℝ)+a) < ‖b‖ := by linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [u] using hh
    · simpa [u] using hh
    exact (hij rfl).elim
  have hs (i : Fin 2) : move (u i) (box (4*a)) ⊆ box (R-1) := by
    intro x h
    obtain ⟨y,hy',rfl⟩ := Finset.mem_map.mp h
    have hu : u i ∈ box B := by
      fin_cases i
      · exact Stress.Fixed.Construction.Displacement.origin_mem _
      exact hb
    exact Critical.Cut.box_subset (by omega : B+4*a ≤ R-1) (add_mem hu hy')
  have hm : boxWord u F = X * shiftReading b Y := by
    funext σ
    simp only [boxWord,Fin.prod_univ_two,u,F,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.mul_apply]
    have hh : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
      funext y
      change σ (0 + y) = σ y
      rw [zero_add]
    rw [hh]
    rfl
  have hp (i : Fin 2) : IsBoundedObservable (F i) := by fin_cases i <;> assumption
  have hl (i : Fin 2) : DependsOn (F i) (box a : Set Site) := by fin_cases i <;> assumption
  have hz := product_price he (fun _ => by omega) (by omega : 0 < R) hs hD
    (fun _ => hc _ ha) hp hl
  rw [hm,Fin.prod_univ_two] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
