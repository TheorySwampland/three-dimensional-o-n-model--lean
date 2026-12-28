module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Test

/-! Real coordinate expansion of a cosine carrying one signed magnetic
charge on each leg. Either orientation is allowed at every slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open scoped Topology ComplexConjugate

def single (b : Bool) (x : Site) : Charge Site :=
  if b then evaluation x else (evaluation x)⁻¹

def phase (b : Bool) (i : Fin 2) : ℂ :=
  if i = 0 then 1 else if b then Complex.I else -Complex.I

variable {n : ℕ}

def charge (s : Fin n → Bool) (x : Fin n → Site) : Charge Site :=
  ∏ i, single (s i) (x i)

def coefficient (s : Fin n → Bool) (l : Fin n → Fin 2) : ℝ :=
  (∏ i, phase (s i) (l i)).re

/-- The continuum expectation of the real part of the magnetic word. -/
def cosine (P : FieldLaw 2) (s : Fin n → Bool) (y : Config 2 n) : ℝ :=
  ∑ l : Fin n → Fin 2, coefficient s l * Component.limit P l y

theorem cost (s : Fin n → Bool) :
    ∑ l : Fin n → Fin 2, |coefficient s l| ≤ (2:ℝ)^n := by
  have hp (b i) : ‖phase b i‖ = 1 := by unfold phase; split_ifs <;> simp
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun l _ =>
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_prod]; simp [hp]))).trans_eq ?_
  simp

private theorem atom (b : Bool) (x : Site) (σ : SpinConfiguration 2) :
    ((single b x (fun z => point (σ z))) : ℂ) =
      ∑ i : Fin 2, phase b i * ((σ x).val i : ℂ) := by
  have he : (point (σ x) : ℂ) = ((σ x).val 0 : ℂ) + (σ x).val 1 * Complex.I := rfl
  cases b
  · change ((point (σ x))⁻¹ : Circle).val = _
    rw [Circle.coe_inv_eq_conj, he]
    simp [phase, Fin.sum_univ_two]
    ring!
  · change (point (σ x) : ℂ) = _
    rw [he]
    simp [phase, Fin.sum_univ_two]
    ring!

theorem expand (s : Fin n → Bool) (x : Fin n → Site) (σ : SpinConfiguration 2) :
    XY.re (charge s x (fun z => point (σ z))) =
      ∑ l : Fin n → Fin 2, coefficient s l * ∏ i, (σ (x i)).val (l i) := by
  let ev : Charge Site →* ℂ :=
    ⟨⟨fun q => (q (fun z => point (σ z)) : ℂ), rfl⟩, fun _ _ => rfl⟩
  change (ev (∏ i, single (s i) (x i))).re = _
  rw [map_prod]
  have he (i : Fin n) : ev (single (s i) (x i)) =
      ∑ j : Fin 2, phase (s i) j * ((σ (x i)).val j : ℂ) := atom _ _ _
  simp only [he, Fintype.prod_sum, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
    Complex.re_sum, Complex.re_mul_ofReal, coefficient]

theorem read_eq (ν : State) (s : Fin n → Bool) (x : Fin n → Site) :
    readCharge ν (charge s x) = ∑ l : Fin n → Fin 2, coefficient s l * spinMoment ν l x := by
  have hi (l : Fin n → Fin 2) : Integrable (fun σ : SpinConfiguration 2 =>
      coefficient s l * ∏ i, (σ (x i)).val (l i)) ν.toMeasure :=
    ((continuous_spinProduct (N := 2) l x).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  simp only [readCharge, expand, integral_finsetSum _ (fun l _ => hi l), integral_const_mul,
    spinMoment]

theorem moving {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {β : ℕ → ℝ} {P : FieldLaw 2} {x : ℕ → Fin n → Site} {y : Config 2 n}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (s : Fin n → Bool) (hi : Function.Injective y)
    (hx : Tendsto (fun k => Stress.position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => (probeUnit ν S p (a k)).val ^ n *
      readCharge (XY.freeState (β k)) (charge s (x k))) atTop (𝓝 (cosine P s y)) := by
  refine (tendsto_finsetSum _ fun l _ =>
    (Component.moving hν hS hp hb ha h l hi hx).const_mul (coefficient s l)).congr fun k => ?_
  rw [read_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
