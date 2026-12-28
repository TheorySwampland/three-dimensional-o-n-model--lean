module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Density.Extension
import Mathlib.Tactic.Ring

/-! # Expanding the actual compact magnetic word

Each term is a word at lattice sites with one cell volume per letter.
Signs are retained in the expansion. A compact positive majorant controls
every restriction to a subset of the site tuples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress (position)
open Stress.Fixed Construction ContactGrid
open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics (shift)

namespace Magnetic

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {p : RealTest}
    {w : Word} {b : Spacing}

def majorized (w : Word) (g : Fin w.n → RealTest) := ∀ i x, |w.test i x| ≤ g i x

theorem majorant (hc : ∀ i, HasCompactSupport ⇑(w.test i)) :
    ∃ g : Fin w.n → RealTest, (∀ i, HasCompactSupport ⇑(g i)) ∧
      (∀ i x, 0 ≤ g i x) ∧ majorized w g := by
  choose g h hg hh hg' hh' he using
    fun i => LeeYang.compact_sub_nonneg_compact (w.test i) (hc i)
  refine ⟨fun i => g i + h i,fun i => (hg i).add (hh i),
    fun i x => add_nonneg (hg' i x) (hh' i x),?_⟩
  intro i x
  rw [he]
  change |g i x - h i x| ≤ g i x + h i x
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hg' i x),abs_of_nonneg (hh' i x)])

def coefficient (w : Word) (b : Spacing) (y : Fin w.n → Site) :=
  packetCoeff b (fun i x => w.test i (position b x)) y

def row (w : Word) (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (b : Spacing) (i : Fin w.n) : Finset Site := (finite_position_support b (hc i)).toFinset

def table (w : Word) (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (b : Spacing) :=
  Fintype.piFinset (row w hc b)

def sample (w : Word) (z : Spacing → Spacing) (b : Spacing)
    (Y : Finset (Fin w.n → Site)) :=
  polynomial z b w.label Y (coefficient w b)

theorem envelope {g : Fin w.n → RealTest} (hg : majorized w g)
    (Y : Finset (Fin w.n → Site)) :
    Envelope b g Y (coefficient w b) := by
  intro y _
  rw [coefficient,packetCoeff_abs,packetCoeff,magneticWeight]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hg i (position b (y i))))
    (pow_nonneg b.property.le _)

theorem expand (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i)) :
    w.sample S z b = sample w z b (table w hc b) := by
  have hh (i : Fin w.n) (x : Site) (hx : x ∉ row w hc b i) :
      w.test i (latticePoint b.val x) = 0 := by
    by_contra hn
    exact hx ((finite_position_support b (hc i)).mem_toFinset.mpr hn)
  refine Eq.trans (b := packet z b w.label (row w hc b)
    (fun i x => w.test i (position b x))) ?_ (packet_polynomial ..)
  funext σ
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Eq.trans (Source.read z b hS (w.label i) (hh i) σ) ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ = b.val ^ 3 * (z b).val * w.test i (latticePoint b.val y) * (σ y).val (w.label i)
  ring

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hc : ∀ i, HasCompactSupport ⇑(w.test i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ {N : ℕ}, 0 < N → ∀ {X : Observable},
      IsBoundedObservable X → DependsOn X (box N : Set Site) →
        ∀ {x : Site} {Y : Finset (Fin w.n → Site)},
          (∀ y ∈ Y, ∀ i, y i - x ∉ box (8*N)) →
          |pair ν X x (sample w (probeUnit ν S p) (a j) Y)| ≤ C * prediction X N := by
  obtain ⟨g,hg,hg',hg''⟩ := majorant hc
  obtain ⟨A,hA,hb⟩ := bounded hν hS hp ha g hg hg'
  obtain ⟨C,hC,ht⟩ := polynomial_price hν
  refine ⟨C*A,by positivity,?_⟩
  filter_upwards [hb] with j hj N hN X hx hs x Y hy
  exact ht hN hx hs hA.le (hj (envelope hg'' Y)) (fun y h _ => hy y h) w.label

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
