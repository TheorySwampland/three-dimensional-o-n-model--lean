module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Gap.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Weak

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

open Gap (coefficient)
open Critical Scaling CenterPlane

variable {a : ℕ → Spacing} {E : Set ℂ} (A : Strip a E)
    {W : Ultrafilter (ℕ × ℕ)} {X : operators Light.Wave.Layer}

theorem row {n : ℕ} {B : Finset Sweep.Site}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : Light.Plane.rowOn W X n B) (h1 : ∀ p, ‖X.val p‖ ≤ 1)
    (hB : OnSide i b m B)
    (hD : Measurable[observed 2 (half (!b) i.succ m)] (A.F n))
    {l r u : ℕ} (hl : 0 < l) (hu : 0 < u) (hr : 0 < r)
    {x y : Whole ν} {D H J : ℝ} (hC : 0 < C) (hd : 0 < D) (hx : ‖x‖ ≤ H) (hy : ‖y‖ ≤ J)
    (hx' : Damped hν b i.succ m ((C:ℂ)⁻¹ • x))
    (hy' : Damped hν b i.succ m ((D:ℂ)⁻¹ • y)) :
    let T := Light.Edge.rowWeak ν W n X
    ‖coefficient (step hν) (A.row hν n) T l r u x y -
      coefficient (step hν) T (A.row hν n) l r u x y‖ ≤
      C*D*error (ν := ν) A n r + 2*H*J*(((r+A.w n/2:ℕ):ℝ)/(min l u:ℕ)) := by
  refine Assembly.row_bound hν hW hX h1 fun T hT => ?_
  refine Gap.route (r := r) (w := A.w n/2) (R := error (ν := ν) A n r) (step_positive hν) (step_norm hν) (A.row_norm hν n)
    (Light.Edge.Fixed.bound hν hT) hl hu hC hd hx hy ?_
  let one := tested_one hν b i.succ_ne_zero m
  exact strip_padded A n (extend i.succ_ne_zero one hx' (l-min l u))
    (extend i.succ_ne_zero one hy' (u-min l u)) hT hB (lt_min hl hu) hr hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word
end
