module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Strip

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
open Time (SlabRead)
open Critical Scaling CenterPlane
open Stiffness.Markov (lower upper)

theorem shift_power (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (x y : Whole ν) :
    ⟪x,(step hν ^ k) y⟫ = ⟪(step hν ^ k) x,y⟫ := by
  have he : (step hν ^ k).adjoint = step hν ^ k := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (step_positive hν).isSelfAdjoint.pow k
  exact (ContinuousLinearMap.adjoint_inner_left (step hν ^ k) y x).symm.trans
    (congrArg (fun A : Whole ν →L[ℂ] Whole ν => ⟪A x,y⟫) he)

theorem padded {B : Finset Sweep.Site} {x y : Whole ν}
    (hx : Prepared hν b i.succ m x) (hy : Prepared hν b i.succ m y)
    (hT : Light.Edge.Fixed hν B 1 T) (hB : OnSide i b m B)
    {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (D : SlabRead (2*w))
    (hD : Measurable[observed 2 (half (!b) i.succ m)] D.value) :
    let L := slab hν (2*w) D.value D.measurable D.bound
    ‖coefficient (step hν) L T l r (l+r+w) x y -
      coefficient (step hν) T L (l+r+w) r l x y‖ ≤
      √(∫ σ, |D.value σ - D.value (shift (Pi.single 0 (4*r+2*w:ℕ)) σ)|^2 ∂ν.toMeasure) := by
  have hz : Time.Tested hν b i.succ m T := by
    simpa only [Complex.ofReal_one,inv_one,one_smul] using
      tested_fixed hν hT zero_lt_one b i.succ_ne_zero m hB
  obtain ⟨_,A,_,⟨a⟩,rfl⟩ := hx
  obtain ⟨_,Y,⟨e⟩,_,rfl⟩ := hy
  have h := Time.padded_span_compare i.succ_ne_zero a hz.toTestedSpan e hl hr D D hD hD
  have had : (star A).adjoint = A := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_adjoint]
  simpa only [had,shift_power,Nat.add_zero,coefficient] using h

variable {a : ℕ → Spacing} {E : Set ℂ} (A : Strip a E) (n : ℕ)

def read : SlabRead (A.w n) where
  value := A.F n
  lower_read := measurable_observed (A.measurable n)
    ((A.support n).mono (fun x (hx : x ∈ Height.slab (a n) (A.w n) E (A.d n)) => hx.2.1))
  upper_read := measurable_observed (A.measurable n)
    ((A.support n).mono (fun x (hx : x ∈ Height.slab (a n) (A.w n) E (A.d n)) => hx.1))
  bound := A.bound n

def error (r : ℕ) : ℝ :=
  √(∫ σ, |A.F n σ - A.F n (shift (Pi.single 0 (4*r+A.w n:ℕ)) σ)|^2 ∂ν.toMeasure)

theorem strip_padded {B : Finset Sweep.Site} {x y : Whole ν}
    (hx : Prepared hν b i.succ m x) (hy : Prepared hν b i.succ m y)
    (hT : Light.Edge.Fixed hν B 1 T) (hB : OnSide i b m B)
    {l r : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hD : Measurable[observed 2 (half (!b) i.succ m)] (A.F n)) :
    ‖coefficient (step hν) (A.row hν n) T l r (l+r+A.w n/2) x y -
      coefficient (step hν) T (A.row hν n) (l+r+A.w n/2) r l x y‖ ≤
      error (ν := ν) A n r := by
  have hw : A.w n = 2*(A.w n/2) := by
    obtain ⟨k,hk⟩ := A.even n
    omega
  have h (w : ℕ) (D : SlabRead w) (he : w = 2*(A.w n/2))
      (hm : Measurable[observed 2 (half (!b) i.succ m)] D.value) :
      let L := slab hν w D.value D.measurable D.bound
      ‖coefficient (step hν) L T l r (l+r+A.w n/2) x y -
        coefficient (step hν) T L (l+r+A.w n/2) r l x y‖ ≤
        √(∫ σ, |D.value σ - D.value (shift (Pi.single 0 (4*r+w:ℕ)) σ)|^2 ∂ν.toMeasure) := by
    subst w
    exact padded hx hy hT hB hl hr D hm
  exact h _ (read A n) hw hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word
end
