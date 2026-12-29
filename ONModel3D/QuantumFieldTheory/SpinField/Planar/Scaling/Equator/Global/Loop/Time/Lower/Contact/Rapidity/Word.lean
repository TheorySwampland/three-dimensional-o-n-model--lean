module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Word
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same lattice word table can be read along any time axis after a finite padding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

local notation "Config" => SpinConfiguration 2

/-- The untruncated lattice correlation of two words displaced by a site. -/
def table (ν : Grid.Law) (A B : List Spectrum.Letter) (v : Site) : ℂ :=
  (∫ σ, Spectrum.evaluate A σ * Spectrum.evaluate B (moveSpin v σ) ∂ν.toMeasure : ℝ)

private theorem evaluate_reindex (A : List Spectrum.Letter) (p : Site → Site) (σ : Config) :
    Spectrum.evaluate (A.map fun a => (a.1, p a.2)) σ = Spectrum.evaluate A (σ ∘ p) := by
  simp only [Spectrum.evaluate, List.map_map, Function.comp_def]

private theorem move_comp (u v : Site) (σ : Config) :
    moveSpin u (moveSpin v σ) = moveSpin (v+u) σ := by
  funext x
  change σ (v+(u+x)) = σ ((v+u)+x)
  rw [add_assoc]

variable {ν : Grid.Law}

private theorem integral_shift (hν : IsFreeBoundaryState betaChi ν) (v : Site)
    (f : Config → ℝ) (hf : Continuous f) :
    (∫ σ, f (moveSpin v σ) ∂ν.toMeasure) = ∫ σ, f σ ∂ν.toMeasure := by
  have hm := (NonGaussian.Threshold.reflected hν).1.stationary v
  have he := integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.symm

theorem table_neg (hν : IsFreeBoundaryState betaChi ν) (A B : List Spectrum.Letter) (v : Site) :
    table ν A B (-v) = table ν B A v := by
  let f (σ : Config) := Spectrum.evaluate A σ * Spectrum.evaluate B (moveSpin (-v) σ)
  have hf : Continuous f := (Spectrum.evaluate_continuous A).mul
    ((Spectrum.evaluate_continuous B).comp (continuous_shift (-v)))
  have hshift := integral_shift hν v f hf
  unfold table
  apply congrArg Complex.ofReal
  change (∫ σ, f σ ∂ν.toMeasure) = _
  rw [← hshift]
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  have hzero : moveSpin (0 : Site) σ = σ := by
    funext x
    change σ (0+x) = σ x
    rw [zero_add]
  dsimp only [f]
  rw [move_comp, add_neg_cancel, hzero, mul_comm]

/-- The letters obtained by reflecting a half-word through the time-zero layer. -/
def left {t : Fin 3} (w : Spectrum.HalfWord t) : List Spectrum.Letter :=
  w.letters.map fun a => (a.1, axisReflection t 0 a.2)

variable {t : Fin 3} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem table_direct (L : Spectrum.Layer ν t H) (w : Spectrum.HalfWord t) (v : Site)
    (hv : 0 ≤ v t) :
    table ν (left w) w.letters v = inner ℂ (L.V w) (L.step v (L.V w)) := by
  rw [L.step_apply v hv, L.pair, Spectrum.kernel, table]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  change _ = w.read (σ ∘ axisReflection t 0) * (w.shift v hv).read σ
  rw [Spectrum.HalfWord.read_shift]
  change Spectrum.evaluate (left w) σ * Spectrum.evaluate w.letters (moveSpin v σ) =
    Spectrum.evaluate w.letters (σ ∘ axisReflection t 0) * Spectrum.evaluate w.letters (moveSpin v σ)
  rw [left, evaluate_reindex]

theorem table_layer (hν : IsFreeBoundaryState betaChi ν) (L : Spectrum.Layer ν t H)
    (A B : List Spectrum.Letter) :
    ∃ (m : ℕ) (x y : H), ∀ v : Site, (m : ℤ) ≤ v t →
      table ν A B v = inner ℂ x (L.step (v - Spectrum.along t (m : ℤ)) y) := by
  classical
  let M : ℕ := (A ++ B).toFinset.sup fun a => (a.2 t).natAbs
  let u : Site := Spectrum.along t (M : ℤ)
  have hM (a : Spectrum.Letter) (ha : a ∈ A ++ B) : -(M : ℤ) ≤ a.2 t ∧ a.2 t ≤ (M : ℤ) := by
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun a : Spectrum.Letter => (a.2 t).natAbs)
      (List.mem_toFinset.mpr ha))
  let p : Spectrum.HalfWord t :=
    ⟨A.map (fun a => (a.1, axisReflection t 0 (a.2-u))), by
      intro a ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      change 0 ≤ axisReflection t 0 (d.2-u) t
      simp only [axisReflection, Function.update_self, zero_sub, Pi.sub_apply, u,
        Spectrum.along_time, neg_nonneg]
      exact sub_nonpos.mpr (hM d (List.mem_append.mpr (Or.inl hd))).2⟩
  let q : Spectrum.HalfWord t :=
    ⟨B.map (fun a => (a.1, u+a.2)), by
      intro a ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      change 0 ≤ (u+d.2) t
      rw [Pi.add_apply, show u t = (M : ℤ) from Spectrum.along_time _ _]
      linarith only [(hM d (List.mem_append.mpr (Or.inr hd))).1]⟩
  refine ⟨2*M, L.V p, L.V q, fun v hv => ?_⟩
  let d : Site := v - Spectrum.along t ((2*M : ℕ) : ℤ)
  have hd : 0 ≤ d t := by
    change 0 ≤ (v - Spectrum.along t ((2*M : ℕ) : ℤ)) t
    rw [Pi.sub_apply, Spectrum.along_time]
    exact sub_nonneg.mpr hv
  have hat (x : Site) : axisReflection t 0 (axisReflection t 0 x) = x := by
    funext i
    by_cases hi : i = t <;> simp [axisReflection, hi]
  have hpu (σ : Config) : p.read (σ ∘ axisReflection t 0) = Spectrum.evaluate A (moveSpin (-u) σ) := by
    change Spectrum.evaluate (A.map (fun a => (a.1, axisReflection t 0 (a.2-u))))
      (σ ∘ axisReflection t 0) = _
    rw [evaluate_reindex A (fun x => axisReflection t 0 (x-u))]
    apply congrArg (Spectrum.evaluate A)
    funext x
    change σ (axisReflection t 0 (axisReflection t 0 (x-u))) = σ ((-u)+x)
    rw [hat, sub_eq_add_neg, add_comm]
  have hdu : d+u = -u+v := by
    have hcast : ((2*M : ℕ) : ℤ) = (M : ℤ) + M := by push_cast; ring
    change v - Spectrum.along t ((2*M : ℕ) : ℤ) + u = _
    rw [hcast, Spectrum.along_add]
    change v-(u+u)+u = _
    abel
  have hqu (σ : Config) :
      (q.shift d hd).read σ = Spectrum.evaluate B (moveSpin v (moveSpin (-u) σ)) := by
    rw [Spectrum.HalfWord.read_shift]
    change Spectrum.evaluate (B.map fun a => (a.1, u+a.2)) (moveSpin d σ) = _
    rw [evaluate_reindex]
    apply congrArg (Spectrum.evaluate B)
    funext x
    change σ (d+(u+x)) = σ (-u+(v+x))
    rw [← add_assoc, hdu, add_assoc]
  change table ν A B v = inner ℂ (L.V p) (L.step d (L.V q))
  rw [L.step_apply d hd, L.pair, Spectrum.kernel, table]
  apply congrArg Complex.ofReal
  let f (σ : Config) := Spectrum.evaluate A σ * Spectrum.evaluate B (moveSpin v σ)
  have hf : Continuous f := (Spectrum.evaluate_continuous A).mul
    ((Spectrum.evaluate_continuous B).comp (continuous_shift v))
  change (∫ σ, f σ ∂ν.toMeasure) = _
  rw [← integral_shift hν (-u) f hf]
  apply integral_congr_ae
  exact .of_forall fun σ => by
    change f (moveSpin (-u) σ) = p.read (σ ∘ axisReflection t 0) * (q.shift d hd).read σ
    rw [hpu, hqu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
