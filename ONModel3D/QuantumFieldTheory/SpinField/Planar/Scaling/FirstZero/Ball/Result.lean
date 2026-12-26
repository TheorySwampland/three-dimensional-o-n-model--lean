module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Selected
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Dimension
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Classify
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Exponent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Increment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full

/-! Pass between the lattice probe unit, the complex unit used in
the comparison argument, and the real component unit required for
the conformal statement. All three refer to the same field up to one
positive constant, independent of the source and the spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision NonGaussian Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {p : RealTest} {h r δ ε : ℝ}
    {A : Source} {T : RealTest →ₗ[ℝ] RealTest} {z : UnitFn} {μ : FieldLaw 2}

private theorem assemble (hw : Input ν S z μ δ) (hg : GridLimit ν z (powerKernel δ))
    (hu : UnitCovariance μ δ) (hs : Shape h r) (ht : Acts δ T)
    (ha : SupportedIn (axialBall h r) A) (he : 0 < ε)
    (hc : Local.Common μ μ (axialBall h r) T A ε) :
    HasConformalLimit ν S δ := by
  obtain ⟨V,hV,hne,hz,hlocal⟩ := recover hw hg hu hs ht ha he hc
  let c : Spacing := ⟨Real.sqrt 2,Real.sqrt_pos.mpr zero_lt_two⟩
  have hc' : c.val ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hm : Input ν S (Collision.adjust c z) (Orbit.change c μ) δ := hw.adjust c
  obtain ⟨M,W,hr⟩ := hm.reconstructs
  obtain ⟨K,hk,hk'⟩ := exists_analytic hr
  have hcon := transport hr.1 hk hk' ht hV hne hz
    (fun l f hf => realword_smul c (hlocal l f hf)) (similar hr hk hm.scales)
  obtain ⟨h₂,h₄⟩ := nonzero hm hr
  exact ⟨hw.lower,hw.upper,_,_,M,W,K,hm.limit,hm.nondegenerate,hm.marginal,h₂,h₄,hr,
    hm.strict,hm.scales,orthogonal_limit hm.free hm.raw hm.limit.1,hk,hk',hcon,
    unit hw hu hc' hr hk,classify hm hr,unique_exponent hm⟩

theorem conformal_of_test (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : GaussianProbe p) (hs : Shape h r) (ht : Acts δ T) (ha : SupportedIn (axialBall h r) A)
    (hi : Inverted δ A A) (he : InversionTest ν S p (axialBall h r) A δ) :
    HasConformalLimit ν S δ := by
  obtain ⟨hf,ε,he',hc⟩ := reduce hν hS hp hs ht ha hi he
  obtain ⟨z,μ,Δ,hw,hg,hu⟩ := Collision.exists_unit hν hS hf
  have hh := to_unit hc hw hp.ne_zero hs ht ha
  obtain rfl := dimension hw hs ht ha he' hh
  exact assemble hw hg hu hs ht ha he' hh

private theorem invariant_of_multiple {η : FieldLaw 2} (hm : IsPositiveMultiple μ η)
    (hi : Invariant η T) : Invariant μ T := by
  obtain ⟨c,rfl⟩ := hm
  exact fun l f hf hd => realword_smul c (hi l f hf hd)

theorem test_of_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hd : 0 < δ) (hd' : δ < 3/2) (hs : Shape h r) (ht : Acts δ T)
    (ha : SupportedIn (axialBall h r) A) (he : HasConformalLimit ν S δ) :
    InversionTest ν S p (axialBall h r) A δ := by
  obtain ⟨_,_,w,η,M,W,K,hl,hn,_,_,_,hr,_,_,_,hk,_,hc,_,_,hu⟩ := he
  have hf : HasFullLimit ν S := ⟨w,η,hl.1,law_ne_zero hn⟩
  obtain ⟨z,μ,Δ,hw,_,hv⟩ := Collision.exists_unit hν hS hf
  have heq := (hu μ (competing hw) Δ).mp hw.scales
  subst Δ
  have hm := competitors_multiple hν hS hp hf μ η (competing hw) (competitor hl.1 hn)
  have hi : Invariant μ T := invariant_of_multiple hm (invariant hr.1 hk ht hc)
  refine test_of_common hw hp hs ht ha zero_lt_one ?_
  rintro _ ⟨B,hb,_,rfl⟩
  exact Contact.first_eq (regular hw) hs ht hv hd hd' hi (ha.add hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
