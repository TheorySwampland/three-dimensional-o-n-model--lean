module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Word

/-! A compact envelope for any product of Cartesian measurements.
The only moment used for the bound is taken on the actual whole row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.ContactGrid
variable {β : ℝ} {Λ : Finset Site} {n : ℕ} {x : Fin n → Site}

open Stress.Multiple.Expansion.Window (Block)
open Equator.Trace.Prediction.Magnetic (price majorized majorant envelope doubled expand
  coefficient table row)
open Stress (position)
variable {S : LatticeFamily} {a z : ℕ → Spacing} {b : ℕ → Length.Band} {Y : FieldLaw 2}

theorem square (hβ : 0 ≤ β) {D : Finset (Fin n → Site)} {q : (Fin n → Site) → ℝ}
    (hy : ∀ y ∈ D, ∀ i, y i ∈ Λ)
    (z : Spacing → Spacing) (a : Spacing) (l : Fin n → Fin 2) :
    (∫ σ, (polynomial z a l D q σ)^2 ∂(XY.freeLaw β Λ).toMeasure) ≤
      price (XY.freeState β) z a D q := by
  unfold price
  rw [polynomial_square, polynomial_square]
  refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
  have hu' := hy u hu
  have hv' := hy v hv
  have huv : ∀ i, Fin.append u v i ∈ Λ := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hu' j
    · rw [Fin.append_right]
      exact hv' j
  have he : Fin.append (fun _ : Fin n => (0 : Fin 2)) (fun _ : Fin n => 0) = fun _ => 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, he]
  exact mul_le_mul_of_nonneg_left (kernel hβ huv z a _)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

def packet (a : Block) : Equator.Trace.Word := .time a.l a.f

def root : Spacing := ⟨Real.sqrt 2,Real.sqrt_pos.mpr zero_lt_two⟩

def unit (u : Spacing) := Collision.adjust root (fun _ => u)

theorem sample_eq (hS : IsRawField S) (a z : Spacing) {p : Block} (hp : p.compact) (σ : SpinConfiguration 2) :
    Moving.sample hS a z (word p) σ =
      polynomial (unit z) a p.l (table (packet p) hp a) (coefficient (packet p) a) σ := by
  have he := congrFun (expand (w := packet p) hS (unit z) a hp) σ
  refine Eq.trans ?_ he
  change (∏ i, Real.sqrt 2 * (z.val * S a σ (componentTest (N := 2) (p.l i) (p.f i)))) =
    ∏ i, (root.val*z.val) * S a σ (componentTest (N := 2) (p.l i) (p.f i))
  simp only [root,mul_assoc]

theorem uniform (hS : IsRawField S) (h : Reheat.Realization S b a z Y) {p : Block} (hp : p.compact) :
    ∃ A > (0:ℝ), ∀ᶠ i in atTop, ∀ Λ : Finset Site,
      (∀ x ∈ table (packet p) hp (a i), ∀ j, x j ∈ Λ) →
      (∫ σ, (Moving.sample hS (a i) (z i) (word p) σ)^2
        ∂(XY.freeLaw (b i) Λ).toMeasure) ≤ A := by
  obtain ⟨g,hg,hg',hg''⟩ := majorant (w := packet p) hp
  let F : Fin ((packet p).n + (packet p).n) → SpinTest 2 :=
    fun i => componentTest (N := 2) 0 (Fin.append g g i)
  let d := mixedMoment (FirstZero.Orbit.change root Y) F
  have hl := fieldLimit_map_smul h.field (tendsto_const_nhds (x := root.val))
  have ht := (hl.2 _ F).2.2
  refine ⟨|d|+1,by positivity,?_⟩
  filter_upwards [ht.eventually_le_const ((le_abs_self d).trans_lt (lt_add_one _))] with i hi Λ hx
  change mixedMoment (FirstZero.Orbit.change root (law (XY.freeState (b i)) S (fun _ => z i) (a i))) F ≤ _ at hi
  rw [← FirstZero.Orbit.law_adjust _ hS] at hi
  simp_rw [sample_eq hS (a i) (z i) hp]
  refine (square (Length.in_band (b i).property).1.le hx (unit (z i)) _ _).trans ?_
  exact (Equator.Trace.Prediction.Magnetic.doubled (Length.input (b i)).positive (unit (z i)) hg hg' (envelope hg'' _)).trans
    ((magnetic_moment _ hS (unit (z i)) (a i) (fun _ => 0) (append_compact hg)).symm.le.trans hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal
end
