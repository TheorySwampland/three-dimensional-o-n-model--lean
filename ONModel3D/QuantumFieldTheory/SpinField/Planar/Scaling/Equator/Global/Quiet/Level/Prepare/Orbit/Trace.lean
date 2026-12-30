module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Orbit.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Limit

/-! Simultaneous approximation of ordered plane readings by products
of entire orbits. The norm bounds do not depend on the smoothing index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set
open Perturb
open Recovery.Plane (space vacuum)
open UniqueCFT.Modular
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

/-- Self-adjointness at zero determines the adjoint at complex arguments. -/
theorem Perturb.Orbit.self_of_zero {V : ℂ → H →L[ℂ] H} (hV : Orbit h h' V)
    (hs : IsSelfAdjoint (V 0)) (z : ℂ) : star (V (conj z)) = V z := by
  refine congrFun (entire_ext hV.adjoint.entire hV.entire fun t => ?_) z
  have he := hV.move t 0
  rw [zero_add] at he
  rw [Complex.conj_ofReal,he,← map_star,hs.star_eq]

variable {ι : Type*} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {X : ι → Field 2 → ℝ} {c : ι → ℝ}

/-- One family approximates every product at angles strictly below half a turn. -/
theorem traceWord_approx (hX : ∀ i, TraceAction M j (c i) (X i))
    (hΩ : j (vacuum Q) = Ω) (ha : AngleReach j (standard h h') ht) :
    ∃ (B : ι → H →L[ℂ] H) (V : ℕ → ι → ℂ → H →L[ℂ] H),
      (∀ i, B i ∈ M ∧ IsSelfAdjoint (B i) ∧ ‖B i‖ ≤ c i ∧
        ∀ l, traceWord hX ((0,i) :: l) = B i (traceWord hX l)) ∧
      (∀ n i, Orbit h h' (V n i) ∧ ‖V n i 0‖ ≤ c i ∧ ∀ z, star (V n i (conj z)) = V n i z) ∧
      (∀ i x, Tendsto (fun n => V n i 0 x) atTop (𝓝 (B i x))) ∧
      ∀ l, Ordered l → (∀ p ∈ l, p.1 < Real.pi) →
        Tendsto (fun n => orbitWord (V n) Ω l) atTop (𝓝 (traceWord hX l)) := by
  choose B hB hsa hb he using traceWord_cons hX
  choose Y hY hlim using fun i => orbit_approx h h' (hB i) (hsa i)
  let V (n : ℕ) (i : ι) := Y i n
  have hn (n i) : ‖V n i 0‖ ≤ c i := (hY i n).2.1.trans (hb i)
  refine ⟨B,V,fun i => ⟨hB i,hsa i,hb i,he i⟩,
    fun n i => ⟨(hY i n).1,hn n i,(hY i n).1.self_of_zero (hY i n).2.2⟩,hlim,fun l hl hlt => ?_⟩
  have hu : ‖Ω‖ ≤ 1 := by rw [← hΩ,j.norm_map,Recovery.Plane.norm_vacuum]
  refine (traceWords hX hΩ ha).tendsto hu
    (W := fun n => orbitWord (V n) Ω) (X := fun n i => V n i 0)
    (fun n => orbitWords (fun i => (hY i n).1) (hn n)) hn
    (fun _ _ _ _ => orbitWord_cons ..) (fun i m _ => ?_) _ l rfl hl hlt
  rw [he]
  exact hlim i _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
