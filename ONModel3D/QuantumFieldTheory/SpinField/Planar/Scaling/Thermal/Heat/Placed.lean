module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Marked
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Three unintegrated covariances with one actual bond suffice for
the layer limit, with positions moving on any of the test windows.
The critical magnetic normalization and the row heat unit are fixed
by the realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Layer

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open Stress (position)
open Reheat (kernel)
open scoped Topology

variable {I : Type} {l : Filter I} [l.IsCountablyGenerated]

theorem Limit.of_sequence {Z : I → Layer} {v : Layer}
    (h : ∀ k : ℕ → I, Tendsto k atTop l → Limit (Z ∘ k) atTop v) : Limit Z l v :=
  ⟨tendsto_iff_seq_tendsto.mpr fun k hk => (h k hk).magnetic,
    tendsto_iff_seq_tendsto.mpr fun k hk => (h k hk).outer,
    tendsto_iff_seq_tendsto.mpr fun k hk => (h k hk).heat,
    tendsto_iff_seq_tendsto.mpr fun k hk => (h k hk).joint⟩

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2} {n : ℕ} {U V W : ℝ}

def edge (e : LatticeBond) : Charge Site := evaluation e.1 / evaluation (target e)

def multiplier (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (i : ℕ) : ℝ :=
  (probeUnit ν S p (reciprocal (u i) (h.pos i))).val

def observed (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (i m : ℕ) (x : Charge Site) (e : LatticeBond) : ℝ :=
  multiplier h i ^ m * (Unit.p ν (u i))⁻¹ *
    ProbabilityTheory.covariance (Heat.cosine x) (bondValue 2 e)
      (Reheat.row (Unit.T ν) t (u i)).toMeasure

theorem observed_eq (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (i m : ℕ) (x : Charge Site) (e : LatticeBond) :
    observed h i m x e = multiplier h i ^ m * (Unit.p ν (u i))⁻¹ *
      mark (Quadrature.row ν t (u i)) x (edge e) := by
  simp only [observed,Quadrature.row,edge,mark_eq_covariance,cosine_bond,Reheat.row]

theorem limit_of_bond (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t)
    {σ : I → ℕ} (hσ : Tendsto σ l atTop) (e : I → LatticeBond)
    (s : Fin n → Bool) {x : I → Fin (n+2) → Site} {y : Config 2 (n+2)}
    (hi : Function.Injective y)
    (hx : Tendsto (fun i => position (reciprocal (u (σ i)) (h.pos (σ i))) ∘ x i) l (𝓝 y))
    (hk : kernel P (y 0 - y 1) ≠ 0) :
    let A := fun i => Kernel.word (x i 0,x i 1)
    let X := fun i => Sign.charge s (Sign.tail (x i))
    let w := fun i => Quadrature.row ν t (u (σ i))
    Tendsto (fun i => observed h (σ i) n (X i) (e i)) l (𝓝 U) →
    Tendsto (fun i => observed h (σ i) (n+2) (A i * X i) (e i)) l (𝓝 V) →
    Tendsto (fun i => observed h (σ i) (n+2) (A i / X i) (e i)) l (𝓝 W) →
    Limit (fun i => lattice (w i) (A i) (edge (e i)) (w i (edge (e i)))
      (Unit.p ν (u (σ i)))⁻¹ (multiplier h (σ i) ^ n) (X i))
      l (magnetic P s y U V W) := by
  intro A X w hu hv hw
  simp only [observed_eq] at hu hv hw
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono
    fun _ hi' => Length.in_band hi'
  refine Limit.of_sequence fun k hk' => ?_
  have hσ' := hσ.comp hk'
  have ha := (vanishing_reciprocal h.strict h.pos).comp hσ'
  have hl : HasFieldLimit atTop (fun j => law (Reheat.row (Unit.T ν) t (u (σ (k j))))
      S (probeUnit ν S p) (reciprocal (u (σ (k j))) (h.pos (σ (k j))))) P :=
    ⟨h.heated.1.comp hσ',fun m f => ⟨(h.heated.2 m f).1,
      fun _ => (h.heated.2 m f).2.1 _,(h.heated.2 m f).2.2.comp hσ'⟩⟩
  exact limit_of_mark (r := fun j => edge (e (k j))) (x := x ∘ k)
    (τ := fun j => (Unit.p ν (u (σ (k j))))⁻¹)
    hν hS hp ha (hσ'.eventually hb) hl s hi (hx.comp hk') hk
    (hu.comp hk') (hv.comp hk') (hw.comp hk')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Layer
