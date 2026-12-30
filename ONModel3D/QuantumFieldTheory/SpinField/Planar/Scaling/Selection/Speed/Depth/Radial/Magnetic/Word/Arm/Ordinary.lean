module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

/-! One finite calibrated experiment supplies all directions of an
ordinary word. The terminal likelihood, the marginal, the marked
numerator, and the pair reference are separate scalar observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Module Meet.Weight WordJet PowerSeries Finset
open Selection.Path.Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

structure Ordinary (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  Ω : Type
  I : Type
  atoms : Finset Ω
  legs : Finset I
  p : Ω → ℝ
  q : Ω → ℝ
  density : Ω → X → Direction
  input : Ω → I → X → Input
  left : ∀ o ∈ atoms, 0 ≤ p o
  right : ∀ o ∈ atoms, 0 ≤ q o
  normalized : ∀ o ∈ atoms, ∀ x, coeff 0 (density o x) = 1
  law : ∀ o ∈ atoms, Graded (density o)
  marginal : ∀ o ∈ atoms, ∀ i ∈ legs, Graded (fun x => (input o i x).density)
  marked : ∀ o ∈ atoms, ∀ i ∈ legs, Graded (fun x => (input o i x).marked)
  pair : ∀ o ∈ atoms, ∀ i ∈ legs, Graded (fun x => (input o i x).pair)

namespace Ordinary

variable (U : Ordinary X)

def table (x : X) : WordJet.Table where
  Ω := U.Ω
  I := U.I
  atoms := U.atoms
  legs := U.legs
  p := U.p
  q := U.q
  density := fun o => U.density o x
  leg := fun o i => (U.input o i x).forecast
  p_nonneg := U.left
  q_nonneg := U.right
  normalized := fun o ho => U.normalized o ho x

def series (x : X) : Direction := ∑ o ∈ U.atoms, C (U.q o) * (U.density o x *
  ∏ i ∈ U.legs, (U.input o i x).forecast.f)

theorem term (x : X) (k : ℕ) :
    coeff k (U.series x) = (U.table x).term k := by
  simp only [series,map_sum,coeff_C_mul,WordJet.Table.term,table]

theorem term_eq (x : X) : U.series x = PowerSeries.mk (U.table x).term := by
  ext k
  rw [U.term,coeff_mk]

theorem graded : Graded U.series := by
  unfold series
  refine Graded.sum fun o ho => (Graded.constant _).mul ((U.law o ho).mul ?_)
  exact Graded.prod fun i hi => Graded.forecast (U.input o i)
    (U.marginal o ho i hi) (U.pair o ho i hi) (U.marked o ho i hi)

theorem zero (x y : X) : coeff 0 (U.series x) = coeff 0 (U.series y) := by
  simp only [coeff_zero_eq_constantCoeff_apply,U.graded.fixed x,U.graded.fixed y]

theorem actual {B K c z : ℝ} {J : ℕ} (x : X)
    (h : Meet.Marker.Restored (U.table x).actual z J B K c) :
    |coeff 0 (U.series 0) - z| ≤ (2*B*(1+K))^U.legs.card * Real.exp (-c*J) := by
  rw [U.zero 0 x,U.term]
  exact WordJet.Table.actual_recovery h

theorem step (V : Ordinary X) {B c : ℝ} {j k : ℕ} (x : X)
    (u : Refine.Step) (h : u.Valid k j B c)
    (h₁ : (U.table x).term k = u.left k) (h₂ : (V.table x).term k = u.right k) :
    |coeff k (U.series x) - coeff k (V.series x)| ≤
      4 * (4*B)^u.legs.card * Real.exp (-(2*c)*j) := by
  rw [U.term,V.term,h₁,h₂]
  exact h.bound

theorem coarse {B K ε : ℝ} (hb : 1 ≤ B) (hk : 1 ≤ K) (he : 0 < ε) (k : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ (J : ℕ) (U : Ordinary X) (x : X), U.legs.card ≤ J →
      Subword U.atoms U.q U.legs (fun o i => |coeff 0 (U.input o i x).forecast.f|) B →
      (∀ d ≤ k, (U.table x).Individual 1 d (4*k) (K * Real.exp (ε*J))) →
      |coeff k (U.series x)| ≤ A * Real.exp (ε*J) * (2*B)^(U.legs.card+1) := by
  obtain ⟨A,hA,h⟩ := WordJet.Table.envelope hb hk he k
  refine ⟨A,hA,fun J V x hv hs hi => ?_⟩
  rw [V.term]
  exact h J (V.table x) hv hs hi

end Ordinary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
