module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom

/-! Double collision removes the threshold atom, while detection of
the thermal line gives a positive atom at its energy. Their combination
proves the strict lower gap and both comparisons of the original heat
unit with the magnetic probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (WordBound)
open Collision (DoubleCollision)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {Δ e : ℝ} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}

theorem Detected.strict (h : Detected Q Δ e) (hw : WordBound Q)
    (hc : DoubleCollision Q) : 2*Δ < e :=
  h.strict_lower hw fun _ d => d.resolution.no_atom d.moments d.separated
    (Crossing.rescale_bound hw d.unit.property.le) d.conformal d.axis (double_smul hc d.unit.val)

/-- One collision condition at this cluster gives a strict lower gap
on the supplied realizing sequence. -/
theorem Recovers.joint_strict (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : StrictMono u)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    (hh : DoubleCollision Q) :
    ∃ Δ e : ℝ, Detected Q Δ e ∧ 1/2 < Δ ∧ Δ ≤ 3/4 ∧ 2*Δ < e ∧
      e + 1/1000 < min (4*Δ) (11/4) ∧ Unit.Scale ν u e ∧ Ratio (Unit.T ν) u (3-e) := by
  obtain ⟨Δ,e,hd,hl,hb,_,hm,hs,hr⟩ := h.joint hν hf hu hc
  have hw := cluster_wick hν hS hf ⟨_, vanishing_reciprocal hu hup, hc.1⟩
  exact ⟨Δ,e,hd,hl,hb,hd.strict hw hh,hm,hs,hr⟩

/-- Temperature/unit.md (3), second line. The positive improvement
is uniform in the two radii and in the realizing cluster. -/
theorem Recovers.relative_power (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hc : ∀ Q ∈ clusterLaws ν S f, DoubleCollision Q) :
    ∃ η c C : ℝ, 0 < η ∧ η ≤ 1/1000 ∧ 0 < c ∧ 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      c * ((R : ℝ) / r) ^ η * (b ν S f r / b ν S f R)^2 ≤ Unit.p ν r / Unit.p ν R ∧
      Unit.p ν r / Unit.p ν R ≤ C * ((r : ℝ) / R) ^ η * (b ν S f r / b ν S f R)^4 :=
  h.relative_of_strict hν hf fun Q hQ _ _ hd =>
    hd.strict (cluster_wick hν hS hf hQ) (hc Q hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
