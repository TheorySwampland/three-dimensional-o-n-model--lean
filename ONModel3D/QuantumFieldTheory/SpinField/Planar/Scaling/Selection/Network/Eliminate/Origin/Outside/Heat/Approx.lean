module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region

/-! Finite approximants of bounded physical support give a single
supported ultraproduct observable at each prescribed tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter MeasureTheory
open Equator.Loop.Time.Light
open Equator.Plane (block layer)
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config}

def FiniteReadout (x : Ultra.sections (Plane.family ν)) (M : ℕ) (p : Index) (B ε : ℝ) : Prop :=
  ∃ h : block p.2.2 (layer M) ⊆ Patch.total p,
  ∃ T : Matrix (UniqueCFT.Entropy.Pattern (block p.2.2 (layer M)))
      (UniqueCFT.Entropy.Pattern (block p.2.2 (layer M))) ℂ,
    ‖T‖ ≤ B ∧ ‖Wave.onRegion h T (Wave.state.val p) - Plane.restrict ν p (x.val p.1)‖ ≤ ε

/-- In each row, a fixed physically bounded square supplies arbitrarily
accurate finite-volume and finite-digit approximants. -/
def Approximation (U : Ultrafilter ℕ) (t : ℕ → ℝ) (x : Ultra.sections (Plane.family ν)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ᶠ i in U, ∃ M : ℕ, (M : ℝ) ≤ C*Real.exp (t i) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, FiniteReadout x M (i,n,k) B ε

set_option maxHeartbeats 800000 in
theorem finite_approximation (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (x : Ultra.sections (Plane.family ν))
    (happrox : Approximation U t x) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Patch, ∃ X : Ultra.operators Wave.Layer,
      Plane.Framed (Plane.nested U W) t P ∧ Wave.On (Plane.nested U W) P X ∧
      ‖Ultra.operator (Plane.nested U W) X (Ultra.vector (Plane.nested U W) Wave.state) -
        Plane.embed hν (Plane.nested_le U hW) (Ultra.vector U x)‖ ≤ ε := by
  classical
  obtain ⟨B,hB,C,hC,hrows⟩ := happrox ε hε
  let H (i M : ℕ) := (M : ℝ) ≤ C*Real.exp (t i) ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, FiniteReadout x M (i,n,k) B ε
  let M (i : ℕ) := if hi : ∃ m, H i m then hi.choose else 0
  have hM : ∀ᶠ i in U, H i (M i) := hrows.mono fun i hi => by
    change ∃ m, H i m at hi
    rw [show M i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  let P : Patch := fun i _ => layer (M i)
  have hP : Plane.Framed (Plane.nested U W) t P := by
    refine ⟨C,hC,Plane.eventually_nested.mpr ?_⟩
    filter_upwards [hM] with i hi
    exact .of_forall fun q y hy j => by
      change y ∈ layer (M i) at hy
      rw [layer,Fintype.mem_piFinset] at hy
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (hy j)
      have ha : |(y j : ℝ)| ≤ (M i : ℝ) := abs_le.mpr ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
      exact ha.trans hi.1
  let Q (p : Index) := FiniteReadout x (M p.1) p B ε
  have hQ : ∀ᶠ p : Index in Plane.nested U W, Q p := by
    apply Plane.eventually_nested.mpr
    filter_upwards [hM] with i hi
    refine Eventually.filter_mono hW (eventually_curry_iff.mpr ?_)
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, FiniteReadout x (M i) (i,n,k) B ε
    exact hi.2
  let A (p : Index) : Wave.Layer p →L[ℂ] Wave.Layer p :=
    if h : Q p then Wave.onRegion h.choose h.choose_spec.choose else 0
  have hA (p : Index) (hp : Q p) : A p = Wave.onRegion hp.choose hp.choose_spec.choose :=
    dite_eq_left hp
  let X : Ultra.operators Wave.Layer := ⟨A,B,fun p => by
    by_cases hp : Q p
    · rw [hA p hp,Edge.norm_onRegion]
      exact hp.choose_spec.choose_spec.1
    · rw [show A p = 0 from dite_eq_right hp,norm_zero]
      exact hB.le⟩
  have hX : Wave.On (Plane.nested U W) P X := hQ.mono fun p hp =>
    ⟨hp.choose,hp.choose_spec.choose,hA p hp⟩
  refine ⟨P,X,hP,hX,?_⟩
  rw [Ultra.operator_vector,Plane.embed_vector,← map_sub]
  apply le_of_tendsto (Ultra.norm_vector (Plane.nested U W) _)
  filter_upwards [hQ] with p hp
  change ‖A p (Wave.state.val p) - Plane.restrict ν p (x.val p.1)‖ ≤ ε
  rw [hA p hp]
  exact hp.choose_spec.choose_spec.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
