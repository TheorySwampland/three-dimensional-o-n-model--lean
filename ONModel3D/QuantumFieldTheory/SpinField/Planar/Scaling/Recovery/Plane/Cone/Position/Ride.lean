module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Discrete

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (place)
open Scaling.Equator.Plane.Bridge (place_zero)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (Whole family)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

private theorem transport_bound (d : Sweep.Site) : ‖transport hν d‖ ≤ 1 :=
  spatial_opNorm_le hν (place d) (place_zero d)

private theorem sandwich_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B C : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) (hc : ‖C‖ ≤ 1) : ‖A*B*C‖ ≤ ‖B‖ :=
  (norm_mul_le (A*B) C).trans ((mul_le_of_le_one_right (norm_nonneg (A*B)) hc).trans
    ((norm_mul_le A B).trans (mul_le_of_le_one_left (norm_nonneg B) ha)))

def translatedReading (d : ℕ → Sweep.Site) (T : Ultra.operators (family ν)) :
    Ultra.operators (family ν) :=
  ⟨fun n => transport hν (d n) * (T.val n : Whole ν →L[ℂ] Whole ν) * transport hν (-d n), by
    obtain ⟨K,hK⟩ := T.property
    exact ⟨K,fun n => (sandwich_bound (transport hν (d n)) (T.val n : Whole ν →L[ℂ] Whole ν)
      (transport hν (-d n)) (transport_bound hν (d n)) (transport_bound hν (-d n))).trans (hK n)⟩⟩

private theorem ride_vacuum (d : ℕ → Sweep.Site) :
    ride hν d (Scaling.Equator.Loop.Time.Light.Plane.vacuum ν) = Scaling.Equator.Loop.Time.Light.Plane.vacuum ν := by
  apply Subtype.ext
  funext n
  exact transport_vacuum hν (d n)

private theorem ride_heat (d : ℕ → Sweep.Site) (p : ℕ → ℕ) (ξ : Ultra.sections (family ν)) :
    ride hν d (Ultra.act (Plane.wholePower (Plane.step hν) (Plane.step_norm hν) p) ξ) =
      Ultra.act (Plane.wholePower (Plane.step hν) (Plane.step_norm hν) p) (ride hν d ξ) := by
  apply Subtype.ext
  funext n
  exact DFunLike.congr_fun ((transport_step hν (d n)).pow_right (p n)).eq (ξ.val n)

private theorem ride_insert (d : ℕ → Sweep.Site) (T : Ultra.operators (family ν))
    (ξ : Ultra.sections (family ν)) :
    ride hν d (Ultra.act T ξ) = Ultra.act (translatedReading hν d T) (ride hν d ξ) := by
  apply Subtype.ext
  funext n
  exact (transport_fixed_apply hν (d n) (T.val n) (ξ.val n)).symm

private theorem reading_bound {t : ℕ → ℝ} {d : ℕ → Sweep.Site}
    {R : ℝ} (hR : 0 < R) (hd : ∀ n i, |(d n i : ℝ)| ≤ R * Real.exp (t n))
    {T : Ultra.operators (family ν)} (hT : Plane.FiniteReading hν t T) :
    Plane.FiniteReading hν t (translatedReading hν d T) := by
  obtain ⟨S,K,hS,hK,h⟩ := hT
  refine ⟨R+S,K,add_pos hR hS,hK,fun n => ?_⟩
  obtain ⟨B,hB,hfix⟩ := h n
  refine ⟨B.map (Equiv.addLeft (d n)).toEmbedding,?_,fixed_transport hν (d n) hfix⟩
  intro x hx j
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  change |(((d n + y) j : ℤ) : ℝ)| ≤ (R+S) * Real.exp (t n)
  rw [Pi.add_apply,Int.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hd n j) (hB y hy j))

/-- A displacement bounded in physical units preserves discrete preparations.
Each translated insertion has the same matrix norm bound and a translated box. -/
theorem ride_discrete {t : ℕ → ℝ} {d : ℕ → Sweep.Site}
    {R : ℝ} (hR : 0 < R) (hd : ∀ n i, |(d n i : ℝ)| ≤ R * Real.exp (t n))
    {ξ : Ultra.sections (family ν)} (hx : Plane.Discrete hν t ξ) :
    Plane.Discrete hν t (ride hν d ξ) := by
  induction hx with
  | vacuum =>
    rw [ride_vacuum]
    exact .vacuum
  | delay hx hs ih =>
    rw [ride_heat]
    exact .delay ih hs
  | insert hx hs hT ih =>
    rw [ride_heat,ride_insert]
    exact .insert ih hs (reading_bound hν hR hd hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
