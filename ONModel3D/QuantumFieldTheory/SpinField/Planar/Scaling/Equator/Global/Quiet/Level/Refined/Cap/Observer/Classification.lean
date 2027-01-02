module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Criterion
import Mathlib.Tactic.Linarith

/-! The two real radial rows have constant primary coefficients and vanishing odd coefficients whenever the logarithmic window estimate and imaginary periodicity hold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Critical Filter Set
open Real (log exp)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Heats radial scaling)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Ward.Evolution (Supports row row_eq)
open Ward.Compare (interval zero_mem)
open Metric
open scoped Topology InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {J : Conjugation H} {p : ℝ → H →L[ℂ] H}
    {X : ℝ → H} {x y : H} {R : Spacing} {r t d : ℝ}
local notation "D₁" => planeNet G.net (ball 0 1)
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T) (F : Space G T V)
    (q : Reading (planeNet G.net (ball 0 1)) G.vacuum J (scaling b) p)
    (hh : Heats J (scaling b) p)
    (f : Compatible J (scaling b) p X)
    (a : Supports u v b R r)
local notation "A₁" => radial J (scaling b) p
local notation "E₁" => standard u v
local notation "U₁" => unitary (standard u v)
local notation "Y₁" => row u v b a (X r)
local notation "L₁" => Submodule.topologicalClosure (LinearMap.range (Row.quarter u v))

open Stress.Insertion.Radial (Eigen Primary primary_mem)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
variable {Q : FieldLaw 2} {Δ c D : ℝ} {s : Radial.System Q Δ} {e : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s e j) (h : Joint Q)
    {W : Scalar.Test Q c → ℂ} {w : ℂ} {hD : 0 < D}
    (hA : ∀ t, ∀ ht : t ∈ Ioc (0:ℝ) 1, Mode.Action e j ht (radial J (scaling b) p t))
local notation "C₀" => Mode.core s c
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "Z₁" => Ward.Evolution.real P u v b a (X r)
local notation "Z₂" => Ward.Evolution.imaginary P u v b a (X r)
local notation "α₀" => trajectory J (scaling b) p (standard u v) X

open Twist (Moderate)
open Twist.Fan (factor factor_le factor_lt)
open Ward.Compare (Label)
variable {m : ℕ}


theorem classify {a : ℝ → ℂ} {l : ℝ} (hc : Continuous a) (hd : 0 < d)
    (hm : 1 ≤ d-l) (hw : Twist.Log.Windows a d (factor d l))
    (hp : Moderate a → Periodic a) :
    (∀ t, a t = a 0) ∧ (1 < d-l → ∀ t, a t = 0) := by
  have hi := factor_le hm
  have h := Twist.Log.classify_periodic ⟨hc,hp (Twist.Log.moderate hc hd hi hw)⟩ hd hi hw
  exact ⟨h.1,fun hl => h.2 (factor_lt hl)⟩

theorem interval_neg (ht : t ∈ interval) : -t ∈ interval :=
  ⟨by linarith only [ht.2],by linarith only [ht.1]⟩

theorem read_constant {z : Primary K₁ Δ d} (hz : z.val ∈ C₀)
    (he : ∀ t ∈ interval, ⟪P.map z.val,Y₁ t⟫_ℂ = ⟪P.map z.val,Y₁ 0⟫_ℂ)
    (ht : t ∈ interval) :
    ⟪Z₁ t,z.val⟫_ℝ = ⟪Z₁ 0,z.val⟫_ℝ ∧ ⟪Z₂ t,z.val⟫_ℝ = 0 := by
  rw [Ward.Evolution.real_zero,Ward.Evolution.real,Ward.Evolution.imaginary,
    real_read P _ hz,real_read P _ hz,imag_read P _ hz,
    ← Complex.coe_smul,← Complex.coe_smul (1/2:ℝ) (_-_),
    inner_smul_right,inner_add_right,inner_smul_right,inner_sub_right,
    he _ ht,he _ (interval_neg ht),sub_self,mul_zero,Complex.zero_im]
  rw [← two_mul,← mul_assoc,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    div_mul_cancel₀ _ two_ne_zero,one_mul]
  exact ⟨rfl,rfl⟩

include q hh f h hA F in
theorem read_classified (hr : r ∈ Ioo (0:ℝ) 1) (hR : 1 < R.val)
    (hi : (r*r)⁻¹ ≤ 1+Boost.Collar.gap 0)
    (hm : 1 ≤ d-m) {z : Primary K₁ Δ d} (hz : z.val ∈ C₀)
    (ha : Admissible J (scaling b) p E₁ (P.map z.val))
    (hw : Twist.Log.Windows (α₀ (P.map z.val)) d (factor d m))
    (hp : Moderate (α₀ (P.map z.val)) → Periodic (α₀ (P.map z.val))) :
    (∀ t ∈ interval, ⟪Z₁ t,z.val⟫_ℝ = ⟪Z₁ 0,z.val⟫_ℝ ∧ ⟪Z₂ t,z.val⟫_ℝ = 0) ∧
    (1 < d-m → ⟪Z₁ 0,z.val⟫_ℝ = 0) := by
  have hd : 0 < d := by linarith only [hm,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨hc,hs⟩ := classify (ha.curve hh f) hd hm hw hp
  have he := fun t (ht : t ∈ interval) => primary u v b F q hh f a P h hA hr hR hi hz ha ht
  refine ⟨fun _ ht => read_constant u v b a P hz (fun t hit => ?_) ht,fun hd' => ?_⟩
  · rw [he _ hit,he _ zero_mem,hc t]
  rw [Ward.Evolution.real_zero,real_read P _ hz,he _ zero_mem,hs hd' 0,smul_zero,Complex.zero_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
