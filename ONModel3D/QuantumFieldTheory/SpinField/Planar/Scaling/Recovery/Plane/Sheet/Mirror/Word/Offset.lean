module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Fixed

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Whole step step_norm step_vacuum step_positive)
open Time (TestedSpan)
open scoped ComplexInnerProductSpace Real
local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {j : Fin 3} {b : Bool} {m : ℤ} {v : Whole ν} {T : Whole ν →L[ℂ] Whole ν}

open Cone.Position (transport offset2 transport_step transport_neg transport_vacuum)
open UniqueCFT.Entropy
open Light.Plane (family count InBox Discrete FiniteReading)
open Light.Ultra (operators sections)
open Assembly (tested_one tested_fixed tested_fixed_star)

variable {i : Fin 2} {K C : ℝ} {k : ℕ} {d : Sweep.Site}

theorem move_step (hν : IsFreeBoundaryState betaChi ν) (d : Sweep.Site)
    (k : ℕ) (x : Whole ν) :
    transport hν d ((step hν ^ k) x) = (step hν ^ k) (transport hν d x) :=
  congrArg (fun A : Whole ν →L[ℂ] Whole ν => A x) ((transport_step hν d).pow_right k).eq

theorem move_apply (hν : IsFreeBoundaryState betaChi ν) (d : Sweep.Site)
    (T : Whole ν →L[ℂ] Whole ν) (x : Whole ν) :
    (transport hν d * T * transport hν (-d)) (transport hν d x) = transport hν d (T x) := by
  have hc : transport hν (-d) * transport hν d = 1 := by
    simpa only [neg_neg] using transport_neg hν (-d)
  have he : transport hν (-d) (transport hν d x) = x :=
    congrArg (fun A : Whole ν →L[ℂ] Whole ν => A x) hc
  change transport hν d (T (transport hν (-d) (transport hν d x))) = _
  rw [he]

theorem moved_delay (hv : Damped hν b i.succ m ((C:ℂ)⁻¹ • transport hν d v))
    (hk : 0 < k) :
    Damped hν b i.succ m ((C:ℂ)⁻¹ • transport hν d ((step hν ^ k) v)) := by
  rw [move_step,← map_smul]
  exact delay i.succ_ne_zero (tested_one hν b i.succ_ne_zero m) hv hk

theorem moved_insert {B : Finset Sweep.Site}
    (hv : Damped hν b i.succ m ((C:ℂ)⁻¹ • transport hν d v))
    (hT : Light.Edge.Fixed hν B K (transport hν d * T * transport hν (-d)))
    (hside : OnSide i b m B) (hK : 0 < K) (hk : 0 < k) :
    Damped hν b i.succ m (((C*K:ℝ):ℂ)⁻¹ • transport hν d ((step hν ^ k) (T v))) := by
  have ha := apply_damped i.succ_ne_zero
    (tested_fixed hν hT hK b i.succ_ne_zero m hside)
    (tested_fixed_star hν hT hK b i.succ_ne_zero m hside) hv
  refine ⟨k,_,hk,ha,?_⟩
  change (step hν ^ k) ((K:ℂ)⁻¹ •
    ((transport hν d * T * transport hν (-d)) ((C:ℂ)⁻¹ • transport hν d v))) = _
  rw [map_smul,map_smul,map_smul,move_apply,move_step,Complex.ofReal_mul,
    mul_inv_rev,mul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word
end
