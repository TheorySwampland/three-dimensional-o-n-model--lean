module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Wedge
public import UniqueCFT.Conformal.Modular.Borchers
public import UniqueCFT.Conformal.Modular.Table.Translation
import UniqueCFT.Analysis.Modular.Complement

/-! The two null translation groups act on opposite sides of the
physical Tomita pair. Their Borchers dilation factors are reciprocal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Modular.Table (translation translate_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H}

/-- The actual translations on both future null axes have
contractive continuations to the upper half-plane. -/
structure Spectrum (T : Translation H) : Prop where
  plus : ∃ A : TubeAxis H, ∀ t : ℝ, A.act t = T.op (0,0,t)
  minus : ∃ A : TubeAxis H, ∀ t : ℝ, A.act t = T.op (-t,0,0)

private def flow (T : Translation H) (a : ℝ → Point) (ha : ∀ s t, a (s+t) = a s + a t) :
    Flow (Motion H) where
  atTime t := translation T (a t)
  add s t := by
    apply LinearIsometryEquiv.ext
    intro x
    change T.op (a (s+t)) x = (T.op (a s) * T.op (a t)) x
    rw [ha,T.add]

private theorem dilate {M : VonNeumannAlgebra H} {Ω : H} (hM : StandardAt M Ω)
    (a : ℝ → Point) (ha : ∀ s t, a (s+t) = a s + a t)
    (hp : ∃ A : TubeAxis H, ∀ t : ℝ, A.act t = T.op (a t))
    (hv : ∀ p, T.op p Ω = Ω)
    (hi : ∀ t, 0 ≤ t → conjugate (translation T (a t)) M ≤ M) :
    (∀ r > 0, ∀ t x, motion (standard hM.1 hM.2) (Real.log r) (T.op (a t) x) =
      T.op (a (r*t)) (motion (standard hM.1 hM.2) (Real.log r) x)) ∧
    (∀ t x, polar (standard hM.1 hM.2) (T.op (a t) x) =
      T.op (a (-t)) (polar (standard hM.1 hM.2) x)) := by
  obtain ⟨A, hA⟩ := hp
  have he (t : ℝ) (x : H) : A.act t x = flow T a ha t x := DFunLike.congr_fun (hA t) x
  have hΩ (t : ℝ) : flow T a ha t Ω = Ω := hv _
  exact ⟨fun _ hr t x => DFunLike.congr_fun (borchers_scale hM.1 hM.2 he hΩ hi hr t) x,
    borchers_reflection hM.1 hM.2 he hΩ hi⟩

variable (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)

theorem half (ht : T.Covariant G.net.alg) (p : Point) (hq : 0 ≤ p.1) (hv : 0 ≤ p.2.2) :
    conjugate (translation T p) (G.net.cut 0) ≤ G.net.cut 0 := by
  change conjugate _ (G.net.alg (region (const 0))) ≤ G.net.alg (region (const 0))
  rw [translate_eq ht, region_const]
  apply G.net.mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨add_pos_of_pos_of_nonneg hx.1 hq,add_pos_of_pos_of_nonneg hx.2 hv⟩

theorem half_dual (ht : T.Covariant G.net.alg) (t : ℝ) (hp : 0 ≤ t) :
    conjugate (translation T (-t,0,0)) (G.net.cut 0).commutant ≤
      (G.net.cut 0).commutant := by
  rw [← conjugate_commutant]
  apply UniqueCFT.Entropy.PulseWord.Algebra.anti
  have he : translation T (-t,0,0) = (translation T (t,0,0))⁻¹ := by
    apply LinearIsometryEquiv.ext
    intro x
    change T.op (-t,0,0) x = T.op (-(t,0,0)) x
    simp
  rw [he, ← conjugate_le]
  exact half ht (t,0,0) hp le_rfl

include ht hv

theorem plus (h : Spectrum T) :
    (∀ r > 0, ∀ t x, boostAt G.vacuum (G.net.cut 0) r (T.op (0,0,t) x) =
      T.op (0,0,r*t) (boostAt G.vacuum (G.net.cut 0) r x)) ∧
    (∀ t x, (mirror G.base).act (T.op (0,0,t) x) =
      T.op (0,0,-t) ((mirror G.base).act x)) := by
  simp only [boostAt_eq G.base]
  exact dilate G.base (fun t => (0,0,t)) (by intros; simp) h.plus hv
    (fun t ht' => half ht _ le_rfl ht')

theorem minus (h : Spectrum T) :
    (∀ r > 0, ∀ t x, boostAt G.vacuum (G.net.cut 0) r (T.op (t,0,0) x) =
      T.op (t/r,0,0) (boostAt G.vacuum (G.net.cut 0) r x)) ∧
    (∀ t x, (mirror G.base).act (T.op (t,0,0) x) =
      T.op (-t,0,0) ((mirror G.base).act x)) := by
  have hM : StandardAt (G.net.cut 0).commutant G.vacuum :=
    ⟨G.base.2, by rw [VonNeumannAlgebra.commutant_commutant]; exact G.base.1⟩
  have he := dilate hM (fun t => (-t,0,0)) (by intros; simp [add_comm]) h.minus hv
    (half_dual ht)
  rw [standard_commutant G.base.1 G.base.2 hM.2] at he
  constructor
  · intro r hr t x
    rw [boostAt_eq G.base]
    simpa only [Real.log_inv, motion_complement, neg_neg, mul_neg, div_eq_inv_mul] using!
      he.1 r⁻¹ (inv_pos.mpr hr) (-t) x
  · intro t x
    simpa only [polar_complement, neg_neg] using! he.2 (-t) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
