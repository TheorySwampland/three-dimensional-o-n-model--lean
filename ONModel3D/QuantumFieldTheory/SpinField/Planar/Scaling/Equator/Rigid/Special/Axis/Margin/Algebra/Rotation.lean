module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Flow
public import UniqueCFT.Entropy.Pulse.FrameMotion
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Flow

/-! Spatial rotations are products of null rotations and the time-preserving rail reflection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open UniqueCFT.Cap (rotate)
open UniqueCFT.Entropy.Pulse (RailMotion open_weylMove)
open UniqueCFT.Geometry.Pulse (railFrame isOpen_railFrame)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open Real Set

private def bend (q r : ℝ) (p : Point) : Point :=
  weylMove 0 q (railFrame 0 (weylMove 0 r (railFrame 0 (weylMove 0 q p))))

private theorem bend_apply (q r : ℝ) (p : Point) :
    let a := 1 + r*q
    let b := q * (2+r*q)
    bend q r p =
      (a^2*p.1 - 2*a*r*p.2.1 - r^2*p.2.2,
       -a*b*p.1 + (a^2+r*b)*p.2.1 + r*a*p.2.2,
       -b^2*p.1 + 2*b*a*p.2.1 + a^2*p.2.2) := by
  simp only [bend,weylMove,nullMove,railFrame,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

private theorem ofSpaceTime_surj (p : Point) :
    ∃ t z x : ℝ, ofSpaceTime t z x = p := by
  obtain ⟨u,x,v⟩ := p
  exact ⟨(v-u)/2,(u+v)/2,x,Prod.ext (by simp [ofSpaceTime]; ring)
    (Prod.ext rfl (by simp [ofSpaceTime]; ring))⟩

private theorem cos_half_sq (θ : ℝ) :
    cos θ = cos (θ/2)^2 - sin (θ/2)^2 := by
  calc
    cos θ = cos (2*(θ/2)) := congrArg cos (by ring)
    _ = _ := by
      rw [cos_two_mul]
      linarith only [sin_sq_add_cos_sq (θ/2)]

private theorem sin_half_mul (θ : ℝ) :
    sin θ = 2 * sin (θ/2) * cos (θ/2) := by
  calc
    sin θ = sin (2*(θ/2)) := congrArg sin (by ring)
    _ = _ := sin_two_mul _

private theorem rotate_trivial (θ : ℝ) (hr : sin (θ/2) = 0) :
    (rotate θ : Point → Point) = id := by
  have hu := sin_sq_add_cos_sq (θ/2)
  have hc : cos θ = 1 := by rw [cos_half_sq,hr]; rw [hr] at hu; linarith
  have hs : sin θ = 0 := by rw [sin_half_mul,hr,mul_zero,zero_mul]
  funext p
  obtain ⟨t,z,x,rfl⟩ := ofSpaceTime_surj p
  rw [Turn.rotate_ofSpaceTime,hc,hs]
  simp

private theorem bend_rotate (θ : ℝ) (hr : sin (θ/2) ≠ 0) :
    bend ((cos (θ/2)-1) / sin (θ/2)) (sin (θ/2)) = (rotate θ : Point → Point) := by
  let r := sin (θ/2)
  let c := cos (θ/2)
  let q := (c-1)/r
  change bend q r = _
  have hu : r^2+c^2=1 := sin_sq_add_cos_sq _
  have ha : 1+r*q=c := by
    dsimp only [q]
    rw [mul_comm r,div_mul_cancel₀ _ hr]
    ring
  have hb : q*(2+r*q) = -r := by
    have he : 2+r*q=1+c := by linarith only [ha]
    rw [he]
    change (c-1)/r * (1+c) = -r
    rw [div_mul_eq_mul_div,div_eq_iff hr]
    linear_combination hu
  funext p
  obtain ⟨t,z,x,rfl⟩ := ofSpaceTime_surj p
  rw [bend_apply,Turn.rotate_ofSpaceTime,cos_half_sq θ,sin_half_mul θ]
  rw [ha,hb]
  change (c^2*(z-t) - 2*c*r*x - r^2*(z+t),
    -c*(-r)*(z-t) + (c^2+r*(-r))*x + r*c*(z+t),
    -(-r)^2*(z-t) + 2*(-r)*c*x + c^2*(z+t)) =
    ofSpaceTime t (z*(c^2-r^2)-x*(2*r*c)) (z*(2*r*c)+x*(c^2-r^2))
  simp only [ofSpaceTime,Prod.mk.injEq]
  exact ⟨by linear_combination -t*hu,by ring,by linear_combination t*hu⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E}

/-- A vacuum-preserving unitary implements each spatial rotation of the physical net. -/
theorem rotations (K : Kinematics G) (R : RailMotion G.net G.vacuum 0) :
    ∃ V : ℝ → Motion E, (∀ θ, V θ G.vacuum = G.vacuum) ∧
      ∀ θ (O : Set Point), IsOpen O → conjugate (V θ) (G.net.alg O) = G.net.alg (rotate θ '' O) := by
  classical
  let V (θ : ℝ) : Motion E :=
    let r := sin (θ/2)
    let q := (cos (θ/2)-1)/r
    if r = 0 then 1 else
      K.weyl.op 0 q * (R.op * (K.weyl.op 0 r * (R.op * K.weyl.op 0 q)))
  refine ⟨V,?_,?_⟩
  · intro θ
    dsimp only [V]
    split
    · rfl
    · simp only [LinearIsometryEquiv.coe_mul,Function.comp_apply,K.vacuum_weyl,R.fixes]
  intro θ O hO
  let r := sin (θ/2)
  let q := (cos (θ/2)-1)/r
  change conjugate (if r = 0 then 1 else
    K.weyl.op 0 q * (R.op * (K.weyl.op 0 r * (R.op * K.weyl.op 0 q)))) (G.net.alg O) = _
  by_cases hr : r = 0
  · rw [ite_eq_left hr,conjugate_one,rotate_trivial θ hr]
    simp
  rw [ite_eq_right hr,conjugate_mul,conjugate_mul,conjugate_mul,conjugate_mul,
    K.weyl_image _ _ _ hO,
    R.image _ (open_weylMove _ _ hO),
    K.weyl_image _ _ _ (isOpen_railFrame _ (open_weylMove _ _ hO)),
    R.image _ (open_weylMove _ _ (isOpen_railFrame _ (open_weylMove _ _ hO))),
    K.weyl_image _ _ _ (isOpen_railFrame _ (open_weylMove _ _ (isOpen_railFrame _ (open_weylMove _ _ hO))))]
  simp only [image_image]
  change G.net.alg (bend q r '' O) = _
  rw [bend_rotate θ hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
