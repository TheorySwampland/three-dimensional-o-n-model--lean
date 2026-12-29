module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Rotation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A vacuum unitary that acts geometrically on the net also acts
geometrically on the translations. The two families of null translations
are half-sided for the same wedge, so their quotient is invariant under the
boosts, and the boosts contract it to the identity. The reflection of one
spatial axis and the null rotations then give all spatial rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap UniqueCFT.Modular
open UniqueCFT.Entropy.Pulse (RailMotion)
open UniqueCFT.Geometry.Pulse (railFrame railFrame_twice isOpen_railFrame)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt boostAt_eq)
open UniqueCFT.Modular.Table (translation translate_eq)
open MagneticNet MagneticNet.Shear MagneticNet.Swap Complex Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {V S : Motion E} {f g : Point → Point} {a : Point}

private def ray (T : Translation E) (V : Motion E) (a : Point) : Flow (Motion E) where
  atTime t := V * translation T (t • a) * V⁻¹
  add s t := by
    apply LinearIsometryEquiv.ext
    intro x
    change V (T.op ((s+t) • a) (V.symm x)) =
      V (T.op (s • a) (V.symm (V (T.op (t • a) (V.symm x)))))
    rw [V.symm_apply_apply, add_smul, T.add]
    rfl

/-- A geometric unitary carries a null translation to the null translation of the base wedge. -/
theorem carry_null (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hs : Null.Spectrum T) (hV : V G.vacuum = G.vacuum)
    (hi : ∀ O, IsOpen O → conjugate V (G.net.alg O) = G.net.alg (f '' O))
    (hg : ∀ O, IsOpen O → IsOpen (g '' O)) (hfg : ∀ p, f (g p) = p)
    (hadd : ∀ p q, f (p + q) = f p + f q) (ha : ∀ t : ℝ, f (t • a) = (0,0,t))
    (hf : Future T a) (t : ℝ) (x : E) : V (T.op (t • a) x) = T.op (0,0,t) (V x) := by
  have hV' : V.symm G.vacuum = G.vacuum := by
    apply V.injective
    rw [V.apply_symm_apply, hV]
  have hback (O : Set Point) (hO : IsOpen O) :
      conjugate V⁻¹ (G.net.alg O) = G.net.alg (g '' O) := by
    have h := hi _ (hg O hO)
    rw [image_image] at h
    simp only [hfg, image_id'] at h
    rw [← h, conjugate_inv]
  have himage (t : ℝ) (O : Set Point) (hO : IsOpen O) :
      conjugate (ray T V a t) (G.net.alg O) = G.net.alg ((fun p => p + (0,0,t)) '' O) := by
    have ho : IsOpen ((fun p => p + t • a) '' (g '' O)) :=
      (Homeomorph.addRight (t • a)).isOpenMap _ (hg O hO)
    change conjugate (V * translation T (t • a) * V⁻¹) _ = _
    rw [conjugate_mul, hback O hO, conjugate_mul, translate_eq ht, hi _ ho, image_image, image_image]
    simp only [hadd, hfg, ha]
  have hfix (t : ℝ) : ray T V a t G.vacuum = G.vacuum := by
    change V (T.op (t • a) (V.symm G.vacuum)) = _
    rw [hV', hv, hV]
  obtain ⟨A,hA⟩ := hf
  let L : E →L[ℂ] E := V.toContinuousLinearEquiv.toContinuousLinearMap
  let L' : E →L[ℂ] E := V.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A' : TubeAxis E := ⟨fun z => L.comp ((A.act z).comp L'), fun x =>
    ((A.upper (L' x)).mono (V.symm.norm_map x).le).map L fun y => (V.norm_map y).le⟩
  have he (t : ℝ) (x : E) : A'.act t x = ray T V a t x := by
    change V (A.act t (V.symm x)) = V (T.op (t • a) (V.symm x))
    rw [hA]
  have hW : IsOpen (UniqueCFT.Geometry.Wedge.region (const 0)) := isOpen_region _
  have hscale {r : ℝ} (hr : 0 < r) (t : ℝ) (x : E) :
      boostAt G.vacuum (G.net.cut 0) r (ray T V a t x) =
        ray T V a (r*t) (boostAt G.vacuum (G.net.cut 0) r x) := by
    have h := borchers_scale G.base.1 G.base.2 he hfix (fun t h0 => ?_) hr t
    · rw [boostAt_eq G.base]
      exact DFunLike.congr_fun h x
    · change conjugate (ray T V a t) (G.net.alg (UniqueCFT.Geometry.Wedge.region (const 0))) ≤ G.net.alg (UniqueCFT.Geometry.Wedge.region (const 0))
      rw [himage t _ hW, region_const]
      apply G.net.mono
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨by simpa using hp.1, by simpa using add_pos_of_pos_of_nonneg hp.2 h0⟩
  let Z (t : ℝ) : Motion E := translation T (0,0,-t) * ray T V a t
  have hZ (t : ℝ) : conjugate (Z t) (G.net.cut 0) = G.net.cut 0 := by
    change conjugate (translation T (0,0,-t) * ray T V a t) (G.net.alg (UniqueCFT.Geometry.Wedge.region (const 0))) =
      G.net.alg (UniqueCFT.Geometry.Wedge.region (const 0))
    rw [conjugate_mul, himage t _ hW, translate_eq ht, image_image]
    congr 1
    refine (image_congr fun p _ => ?_).trans (image_id' _)
    ext <;> simp
  have hZv (t : ℝ) : Z t G.vacuum = G.vacuum := by
    change T.op (0,0,-t) (ray T V a t G.vacuum) = _
    rw [hfix, hv]
  have hinv {r : ℝ} (hr : 0 < r) (t : ℝ) (y : E) : Z t y = Z (r*t) y := by
    let B := boostAt G.vacuum (G.net.cut 0) r
    obtain ⟨x,rfl⟩ := B.surjective y
    change Z t (B x) = Z (r*t) (B x)
    rw [Null.commute_boost (hZv t) (hZ t) r x]
    change B (T.op (0,0,-t) (ray T V a t x)) = T.op (0,0,-(r*t)) (ray T V a (r*t) (B x))
    rw [(Null.translate ht hv hs).1 r hr, hscale hr]
    congr 2
    simp [boost]
  have hone (t : ℝ) (y : E) : Z t y = y := by
    have hl : Tendsto (fun r : ℝ => r*t) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' (0:ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    have h₁ : Tendsto (fun r : ℝ => ray T V a (r*t) y) (𝓝[>] 0) (𝓝 y) := by
      have h := (V.continuous.tendsto _).comp (T.tendsto_op (a := fun r : ℝ => (r*t) • a)
        (by simpa using hl.smul_const a) (V.symm y))
      rw [V.apply_symm_apply] at h
      exact h
    have h₂ : Tendsto (fun r : ℝ => T.op (0,0,-(r*t)) y) (𝓝[>] 0) (𝓝 y) := by
      refine T.tendsto_op ?_ y
      have hc : Continuous fun s : ℝ => ((0,0,-s) : Point) := by fun_prop
      exact (hc.tendsto' 0 0 (by simp)).comp hl
    have h₃ : Tendsto (fun r : ℝ => Z (r*t) y) (𝓝[>] 0) (𝓝 y) := by
      have h := tendsto_iff_dist_tendsto_zero.mp h₁ |>.add (tendsto_iff_dist_tendsto_zero.mp h₂)
      rw [add_zero] at h
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) h)
      refine (dist_triangle _ (T.op (0,0,-(r*t)) y) y).trans (add_le_add_left (le_of_eq ?_) _)
      exact (T.iso _).dist_eq _ _
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h₃
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hinv hr t y
  have h := congrArg (T.op (0,0,t)) (hone t (V x))
  change T.op (0,0,t) (T.op (0,0,-t) (V (T.op (t • a) (V.symm (V x))))) = _ at h
  rw [V.symm_apply_apply, ← mul_apply_eq_comp, ← T.add,
    show ((0,0,t) : Point) + (0,0,-t) = 0 by ext <;> simp, T.zero] at h
  exact h

theorem railFrame_add (p q : Point) : railFrame 0 (p + q) = railFrame 0 p + railFrame 0 q := by
  ext <;> simp [railFrame] <;> ring

theorem exchange_add (p q : Point) : exchange (p + q) = exchange p + exchange q := by
  ext <;> simp [exchange_apply] <;> ring

/-- The null axis with spatial direction along the other coordinate. -/
def side : Point := (-1/2,1/2,1/2)

theorem future_side (hs : Null.Spectrum T) (hS : Implements G T exchange S) (hS2 : S * S = 1) :
    Future T side := by
  obtain ⟨A,hA⟩ := hs.plus
  let L : E →L[ℂ] E := S.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨⟨fun z => L.comp ((A.act z).comp L), fun x =>
    ((A.upper (L x)).mono (S.norm_map x).le).map L fun y => (S.norm_map y).le⟩, fun t => ?_⟩
  ext x
  change S (A.act t (S x)) = _
  rw [hA, hS.translate, show S (S x) = x from DFunLike.congr_fun hS2 x]
  congr 1
  congr 1
  rw [exchange_apply, side]
  ext <;> simp <;> ring

/-- The reflection of the net also reflects the translations. -/
theorem rail_translate (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hs : Null.Spectrum T) (hS : Implements G T exchange S) (hS2 : S * S = 1)
    (R : RailMotion G.net G.vacuum 0) (p : Point) (x : E) :
    R.op (T.op p x) = T.op (railFrame 0 p) (R.op x) := by
  let V := R.op
  have hopen (O : Set Point) (hO : IsOpen O) : IsOpen (railFrame 0 '' O) := isOpen_railFrame 0 hO
  have hm : Future T (-1,0,0) := by
    obtain ⟨A,hA⟩ := hs.minus
    exact ⟨A, fun s => by rw [hA]; congr 1; simp⟩
  have hinv (O : Set Point) (hO : IsOpen O) :
      conjugate V⁻¹ (G.net.alg O) = G.net.alg (railFrame 0 '' O) := by
    have h := R.image _ (hopen O hO)
    rw [image_image] at h
    simp only [railFrame_twice, image_id'] at h
    rw [← h, conjugate_inv]
  have hfix : V⁻¹ G.vacuum = G.vacuum := by
    apply V.injective
    change V (V.symm G.vacuum) = V G.vacuum
    rw [V.apply_symm_apply, R.fixes]
  have h₁ (t : ℝ) (x : E) : V (T.op (-t,0,0) x) = T.op (0,0,t) (V x) := by
    have h := carry_null ht hv hs R.fixes R.image hopen (railFrame_twice 0) railFrame_add
      (a := (-1,0,0)) (fun t => by simp [railFrame]) hm t x
    simpa using h
  have h₂ (t : ℝ) (x : E) : V (T.op (0,0,t) x) = T.op (-t,0,0) (V x) := by
    have h := carry_null ht hv hs hfix hinv hopen (railFrame_twice 0) railFrame_add
      (a := (-1,0,0)) (fun t => by simp [railFrame]) hm t (V x)
    have h' := congrArg V h
    change V (V.symm (T.op (t • (-1,0,0)) (V x))) = V (T.op (0,0,t) (V.symm (V x))) at h'
    rw [V.apply_symm_apply, V.symm_apply_apply] at h'
    simpa using h'.symm
  have hside (t : ℝ) : railFrame 0 (t • side) = t • side := by
    ext <;> simp [railFrame, side] <;> ring
  have hex (t : ℝ) : exchange (t • side) = (0,0,t) := by
    rw [exchange_apply]
    ext <;> simp [side] <;> ring
  have h₃ (t : ℝ) (x : E) : V (T.op (t • side) x) = T.op (t • side) (V x) := by
    have h := carry_null (V := S * V) (f := exchange ∘ railFrame 0) (g := railFrame 0 ∘ exchange)
      ht hv hs (by change S (V G.vacuum) = _; rw [R.fixes, hS.vacuum])
      (fun O hO => by rw [conjugate_mul, R.image O hO, hS.image _ (hopen O hO), image_comp])
      (fun O hO => by rw [image_comp]; exact hopen _ (isOpen_exchange hO))
      (fun p => by simp only [Function.comp_apply, railFrame_twice, exchange_twice])
      (fun p q => by simp only [Function.comp_apply, railFrame_add, exchange_add])
      (a := side) (fun t => by rw [Function.comp_apply, hside, hex])
      (future_side hs hS hS2) t x
    apply S.injective
    change S (V (T.op (t • side) x)) = T.op (0,0,t) (S (V x)) at h
    rw [h, hS.translate, hex]
  have hp : p = (2*p.2.1) • side + ((-(-(p.1+p.2.1)),0,0) + (0,0,p.2.2-p.2.1)) := by
    ext <;> simp [side] <;> ring
  have hr : railFrame 0 p = (2*p.2.1) • side +
      ((0,0,-(p.1+p.2.1)) + (-(p.2.2-p.2.1),0,0)) := by
    ext <;> simp [side, railFrame] <;> ring
  rw [hr]
  conv_lhs => rw [hp]
  simp only [T.add, mul_apply_eq_comp]
  rw [h₃, h₁, h₂]

/-- Translations, a swap of the two spatial axes, a reflection of one axis and the boosts give all rotations. -/
theorem exists_space (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hs : Null.Spectrum T) (hS : Implements G T exchange S) (hS2 : S * S = 1)
    (R : RailMotion G.net G.vacuum 0)
    (hb : ∀ r > 0, Implements G T (boost r) (boostAt G.vacuum (G.net.cut 0) r)) :
    ∃ W : ℝ → Motion E, Space G T W := by
  obtain ⟨Q,hQ,-,-⟩ := strict hS hS2 hb
  have hR : Implements G T (railFrame 0) R.op :=
    ⟨R.fixes, rail_translate ht hv hs hS hS2 R, R.image, fun _ => isOpen_railFrame 0⟩
  have hw (θ : ℝ) : ∃ W : Motion E, Implements G T (rotate θ) W := by
    by_cases hr : Real.sin (θ/2) = 0
    · refine ⟨1, ?_⟩
      rw [Margin.rotate_trivial θ hr]
      exact Implements.one G T
    · let q := (Real.cos (θ/2) - 1) / Real.sin (θ/2)
      have h : Implements G T (Margin.bend q (Real.sin (θ/2))) _ :=
        (hQ q).mul (hR.mul ((hQ (Real.sin (θ/2))).mul (hR.mul (hQ q))))
      rw [Margin.bend_rotate θ hr] at h
      exact ⟨_, h⟩
  choose W hW using hw
  exact ⟨W, ht, hv, hs, hW⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
