module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.PairMotion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Mirrors
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AmplitudeForm

/-! Cubic symmetry and the three mirror inequalities along changing
temperatures. The multiplier of each row acts on the spin direction
before the limit is taken. It need not converge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical (RealTest)
open Critical.Rotation (MirrorState)
open OrderedPhase OrderedPhase.Rotation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (CubicLabel FieldMirror coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror)
open scoped ComplexOrder Topology

namespace Mirror

variable {N : ℕ+} {ι : Type} {l : Filter ι} [l.NeBot]
  {ν : ι → ProbabilityMeasure (SpinConfiguration N)} {P : FieldLaw N}
  {v : ι → SpinSpace N} {s : ι → ℝ} {R : ι → Scale}

private theorem fixed (ρ : ProbabilityMeasure (SpinConfiguration N)) (a : SpinSpace N) (r : Scale) :
    HasFieldLimit atTop (fun _ : ℕ => ρ.map (fluctuation a r)) (ρ.map (fluctuation a r)) :=
  ⟨tendsto_const_nhds, fun _ f =>
    ⟨integrable_fluctuation_product ρ a r f, fun _ => integrable_fluctuation_product ρ a r f,
      tendsto_const_nhds⟩⟩

private theorem pair_scaled (ρ : ProbabilityMeasure (SpinConfiguration N)) (a : SpinSpace N)
    (r : Scale) (t : ℝ) (b : SpinSpace N) :
    fieldPair (ρ.map (fun σ => t • fluctuation a r σ)) b =
      fieldPair (ρ.map (fluctuation a r)) (t • b) := by
  funext f g
  have hc : Continuous (fun ω : Field N => ω (directionTest b f) * ω (directionTest b g)) :=
    (continuous_eval_const _).mul (continuous_eval_const _)
  rw [fieldPair, integral_smul_fluctuation ρ t a r hc, fieldPair]
  simp only [directionTest_smul_left, smul_apply, map_smul]

variable (hl : HasFieldLimit l (fun k => (ν k).map
  (fun σ => s k • fluctuation (v k) (R k) σ)) P)

include hl in
theorem mixedMoment_cubic (hc : ∀ k, Critical.HasCubicSymmetry (ν k))
    (a : CubicLabel) {n : ℕ} (f g : Fin n → SpinTest N)
    (hfg : ∀ i x, g i x = f i (a.pointEquiv x)) :
    mixedMoment P g = mixedMoment P f := by
  refine tendsto_nhds_unique_of_eventuallyEq (hl.2 n g).2.2 (hl.2 n f).2.2 ?_
  filter_upwards with k
  rw [mixedMoment_smul_fluctuation, mixedMoment_smul_fluctuation,
    mixedMoment_cubic_of_limit (hc k) (fixed (ν k) (v k) (R k)) a f g hfg]

include hl in
theorem positive {m : FieldMirror} (hr : ∀ k, MirrorState (ν k) m) (b : SpinSpace N) :
    MirrorPositive (fieldPair P b) m := by
  intro I _ c f hf hside
  let Q (k : ι) := fieldPair ((ν k).map (fun σ => s k • fluctuation (v k) (R k) σ)) b
  have ht (u w : RealTest) :
      Tendsto (fun k => Q k u w) l (𝓝 (fieldPair P b u w)) := by
    simpa only [Q, fieldPair, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using (hl.2 2 ![directionTest b u, directionTest b w]).2.2
  have hsum : Tendsto (fun k => ∑ i, ∑ j,
      star (c i) * c j * (Q k (m.reflectTest (f i)) (f j) : ℂ)) l
      (𝓝 (∑ i, ∑ j, star (c i) * c j * (fieldPair P b (m.reflectTest (f i)) (f j) : ℂ))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (ht (m.reflectTest (f i)) (f j))).const_mul _
  refine ge_of_tendsto' hsum fun k => ?_
  have hp : MirrorPositive (Q k) m := by
    rw [show Q k = _ from pair_scaled (ν k) (v k) (R k) (s k) b]
    exact mirrorPositive_of_limit m (hr k).positive (hr k).preserving
      (fixed (ν k) (v k) (R k)) _
  exact hp I c f hf hside

end Mirror

variable {D : ℝ} {P : FieldLaw 2}

/-- Signed permutations act on every slot of the same joint moment. -/
theorem InWindow.mixedMoment_cubic (h : InWindow D P) (a : CubicLabel) {n : ℕ}
    (f g : Fin n → SpinTest 2) (hfg : ∀ i x, g i x = f i (a.pointEquiv x)) :
    mixedMoment P g = mixedMoment P f := by
  obtain ⟨b, u, _, _, hl⟩ := h
  exact Mirror.mixedMoment_cubic (ν := fun k => XY.freeState (b k)) (v := fun _ => 0)
    (R := fun k => scale (u k)) (s := fun k => multiplier (b k) (u k)) hl
    (fun k => (input (b k)).reflected.cubic) a f g hfg

theorem InWindow.cubic (h : InWindow D P) : Cubic (fieldPair P first) := by
  intro a f g
  have he := h.mixedMoment_cubic a ![directionTest first f, directionTest first g]
    ![directionTest first (a.orbitProbe f), directionTest first (a.orbitProbe g)]
    (fun i => by fin_cases i <;> intro x <;> rfl)
  simpa only [mixedMoment, fieldPair, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] using he

theorem InWindow.mirrorPositive (h : InWindow D P) {m : FieldMirror}
    (hr : ∀ β : Band, MirrorState (XY.freeState β) m) (a : SpinSpace 2) :
    MirrorPositive (fieldPair P a) m := by
  obtain ⟨b, u, _, _, hl⟩ := h
  exact Mirror.positive (ν := fun k => XY.freeState (b k)) (v := fun _ => 0)
    (R := fun k => scale (u k)) (s := fun k => multiplier (b k) (u k)) hl
    (fun k => hr (b k)) a

theorem InWindow.axis (h : InWindow D P) (i : Fin 3) :
    MirrorPositive (fieldPair P first) (coordinateFieldMirror i) :=
  h.mirrorPositive (fun β => MirrorState.axis (input β).reflected i) first

theorem InWindow.diagonal (h : InWindow D P) (i j : Fin 3) (hij : i ≠ j) :
    MirrorPositive (fieldPair P first) (diagonalFieldMirror i j hij) :=
  h.mirrorPositive (fun β => MirrorState.diagonal (input β).reflected i j hij) first

theorem InWindow.negativeDiagonal (h : InWindow D P) (i j : Fin 3) (hij : i ≠ j) :
    MirrorPositive (fieldPair P first) (negativeDiagonalFieldMirror i j hij) :=
  h.mirrorPositive (fun β => MirrorState.negativeDiagonal (input β).reflected i j hij) first

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
end
