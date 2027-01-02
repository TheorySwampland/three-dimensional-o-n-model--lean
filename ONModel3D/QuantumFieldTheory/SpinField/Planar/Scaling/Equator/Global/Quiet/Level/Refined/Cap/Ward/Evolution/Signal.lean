module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Tube
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Ring

/-! Combining a coefficient with the conjugate coefficient at negative
time recovers precisely the two real rows. Its time derivative
acquires the same combination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set Metric
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Speed)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {R : Spacing} {r t : ℝ}
    {x y : H}
local notation "B" => planeNet G.net (ball 0 1)
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field
variable {Q : FieldLaw 2} {Δ c : ℝ} {s : Radial.System Q Δ} {d : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s d j)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "C₀" => Mode.core s c
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)
open scoped ComplexConjugate
variable {z : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    {h : Supports u v b R r}

def value (h : Supports u v b R r) (x : H) (t : ℝ) : E →L[ℝ] ℂ :=
  ((innerSL ℂ (row u v b h x t)).restrictScalars ℝ).comp P.map

def signal (h : Supports u v b R r) (x : H) (z : E) (t : ℝ) :=
  value P u v b h x t z + conj (value P u v b h x (-t) z)

theorem real_read (hv : z ∈ C₀) (h : Supports u v b R r) (x : H) (t : ℝ) :
    (signal P u v b h x z t).re = 2 * ⟪real P u v b h x t,z⟫_ℝ := by
  rw [real,Observer.realPart_pair P _ hv,← Complex.coe_smul,inner_smul_left,inner_add_left]
  change (⟪row u v b h x t,P.map z⟫_ℂ + conj (⟪row u v b h x (-t),P.map z⟫_ℂ)).re = _
  simp only [Complex.conj_ofReal,Complex.add_re,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem imaginary_read (hv : z ∈ C₀) (h : Supports u v b R r) (x : H) (t : ℝ) :
    (signal P u v b h x z t).im = -2 * ⟪imaginary P u v b h x t,z⟫_ℝ := by
  rw [imaginary,Observer.imag_read P _ hv,← inner_conj_symm (P.map z),
    ← Complex.coe_smul,inner_smul_left,inner_sub_left]
  change (⟪row u v b h x t,P.map z⟫_ℂ + conj (⟪row u v b h x (-t),P.map z⟫_ℂ)).im = _
  simp only [Complex.conj_ofReal,Complex.add_im,Complex.sub_im,Complex.conj_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem signal_deriv {f g : ℝ → ℂ} (hd : ∀ t ∈ Compare.interval,
    HasDerivAt f (Complex.I*g t) t) (ht : t ∈ Compare.interval) :
    HasDerivAt (fun t => f t + conj (f (-t))) (Complex.I*(g t + conj (g (-t)))) t := by
  have hn := (hd _ (opposite ht)).scomp t (hasDerivAt_id' t).neg
  rw [neg_smul,one_smul] at hn
  have he := (hd _ ht).fun_add hn.star
  simpa only [Complex.star_def,Function.comp_apply,map_neg,map_mul,Complex.conj_I,
    neg_mul,neg_neg,mul_add] using he

theorem signal_zero {z y : E} (h : Supports u v b R r) (x : H)
    (hd : ∀ t ∈ Compare.interval, HasDerivAt (fun t => value P u v b h x t z)
      (Complex.I * value P u v b h x t y) t)
    (hz : ∀ t ∈ Compare.interval, signal P u v b h x z t = signal P u v b h x z 0)
    (ht : t ∈ Compare.interval) :
    signal P u v b h x y t = 0 := by
  have he : HasDerivAt (signal P u v b h x z) (Complex.I * signal P u v b h x y t) t :=
    signal_deriv (g := fun p => value P u v b h x p y) hd ht
  have hx : HasDerivAt (signal P u v b h x z) 0 t :=
    (hasDerivAt_const t _).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht).mono fun p hp => hz p hp)
  exact (mul_eq_zero.mp (he.unique hx)).resolve_left Complex.I_ne_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
