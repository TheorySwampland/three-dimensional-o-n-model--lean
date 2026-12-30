module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Offset

/-! A tested word with positive heat between insertions can be read in
both temporal directions, also after a simultaneous spatial translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open UniqueCFT.Entropy
open Time (TestedSpan)
open scoped Real

open Recovery.Plane.Sheet.Mirror (OnSide)
open Cone.Position (transport transport_step transport_neg)
open Assembly (tested_one tested_fixed tested_fixed_star)

variable {β : Band} {j : Fin 3} {b : Bool} {m : ℤ}
  {v : Whole β} {T : Whole β →L[ℂ] Whole β}

/-- The endpoint can be read from either direction of time, by
reversing the insertion order and taking each matrix adjoint. -/
def Prepared (β : Band) (b : Bool) (j : Fin 3) (m : ℤ)
    (v : Whole β) : Prop :=
  ∃ (n : ℕ) (A : Whole β →L[ℂ] Whole β),
    Nonempty (TestedSpan β b j m n A) ∧ Nonempty (TestedSpan β b j m n (star A)) ∧
      A ((unitVector β)) = v

def Damped (β : Band) (b : Bool) (j : Fin 3) (m : ℤ)
    (v : Whole β) : Prop :=
  ∃ (k : ℕ) (u : Whole β), 0 < k ∧ Prepared β b j m u ∧ (step β ^ k) u = v

private theorem one_eq (β : Band) :
    star (1 : Whole β →L[ℂ] Whole β) = 1 := star_one (Whole β →L[ℂ] Whole β)

private theorem reverse_word {H : Type*} [Monoid H] [StarMul H] (A B S : H)
    (h : IsSelfAdjoint S) (k : ℕ) :
    star (A * S ^ k * B) = star B * S ^ k * star A := by
  rw [star_mul,star_mul,star_pow,h,mul_assoc]

theorem prepared_one (h : Time.Tested β b j m 1) : Prepared β b j m ((unitVector β)) := by
  refine ⟨0,1,⟨h.toTestedSpan⟩,?_,rfl⟩
  rw [one_eq β]
  exact ⟨h.toTestedSpan⟩

theorem damped_vacuum (h : Time.Tested β b j m 1) : Damped β b j m ((unitVector β)) :=
  ⟨1,_,Nat.one_pos,prepared_one h,by rw [pow_one,step_vacuum]⟩

theorem apply_damped (hj : j ≠ 0) (A : Time.Tested β b j m T) (A' : Time.Tested β b j m (star T))
    (hv : Damped β b j m v) : Prepared β b j m (T v) := by
  obtain ⟨k,u,hk,⟨n,B,⟨d⟩,⟨d'⟩,rfl⟩,rfl⟩ := hv
  refine ⟨_,T * step β ^ k * B,⟨TestedSpan.comp hj A.toTestedSpan d hk⟩,?_,rfl⟩
  have he : star (T * step β ^ k * B) = star B * step β ^ k * star T :=
    reverse_word T B (step β) (step_positive β).isSelfAdjoint k
  rw [he,show 0+2*k+n = n+2*k+0 by omega]
  exact ⟨TestedSpan.comp hj d' A'.toTestedSpan hk⟩

theorem prepare (hj : j ≠ 0) (h : Time.Tested β b j m 1)
    (hv : Damped β b j m v) : Prepared β b j m v :=
  apply_damped hj h (by rw [one_eq β]; exact h) hv

theorem delay (hj : j ≠ 0) (h : Time.Tested β b j m 1)
    (hv : Damped β b j m v) {k : ℕ} (hk : 0 < k) :
    Damped β b j m ((step β ^ k) v) :=
  ⟨k,v,hk,prepare hj h hv,rfl⟩

variable {i : Fin 2} {K C : ℝ} {k : ℕ} {d : Sweep.Site}

theorem move_step (β : Band) (d : Sweep.Site)
    (k : ℕ) (x : Whole β) :
    transport β d ((step β ^ k) x) = (step β ^ k) (transport β d x) :=
  congrArg (fun A : Whole β →L[ℂ] Whole β => A x) ((transport_step β d).pow_right k).eq

theorem move_apply (β : Band) (d : Sweep.Site)
    (T : Whole β →L[ℂ] Whole β) (x : Whole β) :
    (transport β d * T * transport β (-d)) (transport β d x) = transport β d (T x) := by
  have hc : transport β (-d) * transport β d = 1 := by
    simpa only [neg_neg] using transport_neg β (-d)
  have he : transport β (-d) (transport β d x) = x :=
    congrArg (fun A : Whole β →L[ℂ] Whole β => A x) hc
  change transport β d (T (transport β (-d) (transport β d x))) = _
  rw [he]

theorem moved_delay (hv : Damped β b i.succ m ((C:ℂ)⁻¹ • transport β d v))
    (hk : 0 < k) :
    Damped β b i.succ m ((C:ℂ)⁻¹ • transport β d ((step β ^ k) v)) := by
  rw [move_step,← map_smul]
  exact delay i.succ_ne_zero (tested_one β b i.succ_ne_zero m) hv hk

theorem moved_insert {B : Finset Sweep.Site}
    (hv : Damped β b i.succ m ((C:ℂ)⁻¹ • transport β d v))
    (hT : Edge.Fixed β B K (transport β d * T * transport β (-d)))
    (hside : OnSide i b m B) (hK : 0 < K) (hk : 0 < k) :
    Damped β b i.succ m (((C*K:ℝ):ℂ)⁻¹ • transport β d ((step β ^ k) (T v))) := by
  have ha := apply_damped i.succ_ne_zero
    (tested_fixed β hT hK b i.succ_ne_zero m hside)
    (tested_fixed_star β hT hK b i.succ_ne_zero m hside) hv
  refine ⟨k,_,hk,ha,?_⟩
  change (step β ^ k) ((K:ℂ)⁻¹ •
    ((transport β d * T * transport β (-d)) ((C:ℂ)⁻¹ • transport β d v))) = _
  rw [map_smul,map_smul,map_smul,move_apply,move_step,Complex.ofReal_mul,
    mul_inv_rev,mul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word
end
