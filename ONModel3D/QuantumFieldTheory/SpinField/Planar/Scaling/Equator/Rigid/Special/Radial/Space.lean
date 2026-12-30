module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Tube
public import UniqueCFT.Entropy.Pulse.Net
import UniqueCFT.Conformal.Modular.Table.Translation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The translations, the heat and the regions of a vacuum with positive energy
satisfy the hypotheses of the local current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (position plane shadow develop isOpen_develop continuous_plane
  continuous_position continuous_time position_plane time_plane)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open Axis.Dilation (along)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {W : ℝ → Motion E}

/-- The space-time point with given time and plane position. -/
def place (p : ℝ × ℂ) : Point := p.1 • Axis.Dilation.unit + plane p.2

theorem time_place (p : ℝ × ℂ) (q : Point) :
    UniqueCFT.Geometry.Pulse.time (q + place p) = UniqueCFT.Geometry.Pulse.time q + p.1 := by
  simp only [place,Axis.Dilation.unit,plane,UniqueCFT.Geometry.Pulse.time,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    smul_eq_mul]
  ring

theorem position_place (p : ℝ × ℂ) (q : Point) : position (q + place p) = position q + p.2 := by
  apply Complex.ext
  · simp [place,Axis.Dilation.unit,plane,position]
  · simp only [place,Axis.Dilation.unit,plane,position,Prod.smul_mk,Prod.fst_add,Prod.snd_add,smul_eq_mul,Complex.add_im]
    ring

theorem place_add (p q : ℝ × ℂ) : place (p + q) = place p + place q := by
  have h : plane (p.2 + q.2) = plane p.2 + plane q.2 := by
    simp only [plane,Complex.add_im,Complex.add_re,Prod.mk_add_mk]
  rw [place,Prod.fst_add,Prod.snd_add,h,add_smul,place,place]
  abel

theorem continuous_place : Continuous place := by unfold place; fun_prop

/-- Translations in time and space. -/
def travel (T : Translation E) (p : ℝ × ℂ) : Motion E := translation T (place p)

omit [CompleteSpace E] in
theorem travel_apply (p : ℝ × ℂ) (v : E) : travel T p v = T.op (place p) v := rfl

omit [CompleteSpace E] in
theorem travel_shift (T : Translation E) : Shift (travel T) where
  zero := by
    ext v
    have h : place 0 = 0 := by simp [place,plane]
    change T.op (place 0) v = v
    rw [h,T.zero]
    rfl
  add p q := by
    ext v
    change T.op (place (p + q)) v = T.op (place p) (T.op (place q) v)
    rw [place_add,T.add]
    rfl
  strong v := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hl : Tendsto (fun q => place (q - p)) (𝓝 p) (𝓝 0) := by
      have h : Continuous fun q => place (q - p) := continuous_place.comp (continuous_sub_right p)
      have h₀ : place (p - p) = 0 := by simp [place,plane]
      simpa only [h₀] using h.tendsto p
    refine (T.tendsto_op hl (T.op (place p) v)).congr fun q => ?_
    change _ = T.op (place q) v
    have h := DFunLike.congr_fun (T.add (place (q - p)) (place p)) v
    rw [← place_add,sub_add_cancel] at h
    exact h.symm

/-- The double cone of radius r around the origin. -/
def near (r : ℝ) : Set Point := {q | |UniqueCFT.Geometry.Pulse.time q| + ‖position q‖ < r}

/-- The points in a half space which are space-like to the double cone and seven radii away. -/
def far (r : ℝ) : Set Point := {q | 7*r < (position q).re - |UniqueCFT.Geometry.Pulse.time q|}

variable (S : Axis.Dilation.Space G T W)
include S

theorem space_clock : Clock (time (travel T)) (flame S.clock) := by
  have hR := travel_shift T
  refine clock S.clock_continues ⟨hR.zero,fun s t => ?_⟩ fun t v => ?_
  · have h := hR.add (s,0) (t,0)
    rwa [Prod.mk_add_mk,add_zero] at h
  · change T.op (t • Axis.Dilation.unit + plane 0) v = T.op (t • Axis.Dilation.unit) v
    have h : plane 0 = 0 := by simp [plane]
    rw [h,add_zero]

theorem space_heat {a : ℝ} (ha : 0 ≤ a) (p : ℝ × ℂ) (v : E) :
    flame S.clock a (travel T p v) = travel T p (flame S.clock a v) :=
  S.heat_translation ha (place p) v

theorem space_symmetric {a : ℝ} (ha : 0 < a) (v w : E) :
    ⟪flame S.clock a v,w⟫_ℂ = ⟪v,flame S.clock a w⟫_ℂ :=
  (S.clock_continues.symmetric ha.le v w).symm

theorem space_fixed (t : ℝ) : time (travel T) t G.vacuum = G.vacuum := S.fixed _

theorem space_move (p : ℝ × ℂ) {O O' : Set Point} (h : ∀ q ∈ O, q + place p ∈ O') {X : E →L[ℂ] E}
    (hX : X ∈ G.net.alg O) : (travel T p).conjStarAlgEquiv X ∈ G.net.alg O' := by
  have h₁ : (travel T p).conjStarAlgEquiv X ∈ conjugate (translation T (place p)) (G.net.alg O) := by
    refine mem_conjugate.mpr ?_
    change (travel T p).conjStarAlgEquiv.symm ((travel T p).conjStarAlgEquiv X) ∈ _
    rwa [StarAlgEquiv.symm_apply_apply]
  rw [translate_eq S.covariant] at h₁
  refine G.net.mono ?_ h₁
  rintro _ ⟨q,hq,rfl⟩
  exact h q hq

omit S [CompleteSpace E] in
theorem open_near (r : ℝ) : IsOpen (near r) :=
  isOpen_lt (continuous_time.abs.add continuous_position.norm) continuous_const

omit S [CompleteSpace E] in
theorem open_far (r : ℝ) : IsOpen (far r) :=
  isOpen_lt continuous_const ((Complex.continuous_re.comp continuous_position).sub continuous_time.abs)

omit S [CompleteSpace E] in
theorem develop_norm {q : Point} {U : Set ℂ} (h : ∀ z : ℂ, ‖z - position q‖ ≤ |UniqueCFT.Geometry.Pulse.time q| → z ∈ U) :
    q ∈ develop U := by
  intro z hz
  exact h z (by rwa [← dist_eq_norm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
