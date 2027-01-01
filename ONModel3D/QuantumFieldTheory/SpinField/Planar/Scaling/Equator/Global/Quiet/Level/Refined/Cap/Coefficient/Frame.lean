module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Payment

/-! A price on the actual quarter vector gives the magnetic estimate with unchanged constants. Multiplying by the radius of the common frame cancels the denominator of each local scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Critical Critical.Interaction Filter MeasureTheory Set Metric
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground boostAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Stress.Insertion.Radial (flow Eigen Lowest Primary primary_mem angles planeFrame plane_orthogonal)
open NonGaussian (betaChi)
open Real (exp log)
open scoped Topology InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : FieldLaw 2} {c Δ d r b t : ℝ} {m : ℕ}
    {j : space Q →ₗᵢ[ℂ] H} {s : Radial.System Q Δ}
    {a : Scalar.Law Q c Δ} (P : Mode.Embedding s a j)
    {x y : H}
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "A₀" => angles s.geometry.conformal s.geometry.bounded d
local notation "C₀" => Mode.core s c
local notation "V₀" => Primary G₀ Δ d

open Ward.Spin (Rotations frame frame_eigen frame_val)
open Stress.Insertion.Radial (spatial turn spatial_inner)
open UniqueCFT.Geometry.Wedge (Translation)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (scaling disk disk_standard)
variable [CompleteSpace H] {G : Ground H} {U W : Motion H}
    {T : Translation H} {V : ℝ → Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {B : VonNeumannAlgebra H} {Ω : H}
local notation "D₁" => planeNet G.net (ball 0 1)

open UniqueCFT.Geometry.Wedge (conjugate_mul conjugate_inv)
open UniqueCFT.Modular.Inclusion (Kinematics boostAt_eq)
open Thermal.Dose.Transport.Physical (disk_dilate)
variable {w C R θ σ : ℝ}
local notation "M₀" => boostAt G.vacuum (G.net.cut 0)

variable (h : Joint Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (g : Scalar.Placement G j W a k) (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
local notation "L₀" => Submodule.topologicalClosure (LinearMap.range (Row.quarter u v))

open Thermal.Dose.Transport.Physical (unitRadial radial unit_mem)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Geometry.Wedge (Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Twist.Price (Bounded Actual)
variable {J : Conjugation H} {l : Flow (Motion H)} {p' : ℝ → H →L[ℂ] H}
    {F : H → ℝ}

include h in
theorem prepared (m : ℕ) {q : Reading B G.vacuum J l p'}
    (hB : B = D₁) (hA : Mode.Action a j ⟨unit_mem.1,unit_mem.2.le⟩ (unitRadial J l p'))
    (hF : Twist.Price.Bounded q U F d b) :
    ∃ y, Actual u v (F ∘ U.symm) y ∧ Priced P d m b y := by
  subst B
  obtain ⟨y,hy,hw⟩ := hF
  exact ⟨y,hy,(costs P h hA hw).priced m⟩

theorem cancel (hC : 0 < C) (hR : 0 < R) (b l σ w d : ℝ) :
    C^d * (2*(b*(R/C)^d)*exp (l*|σ*log w|)) =
      2*b*R^d*exp (l*|σ*log w|) := by
  rw [Real.div_rpow hR.le hC.le]
  have hh := (Real.rpow_pos_of_pos hC d).ne'
  field_simp

omit [CompleteSpace H] in
theorem entry (hC : 0 < C) (hR : 0 < R) (hw : 0 ≤ b)
    (hF : Priced P d m (2*(b*(R/C)^d)*exp (m*|σ*log w|)) y)
    {z : V₀} (hz : z.val ∈ C₀) (hz' : ‖z‖ ≤ 1)
    (he : (A₀).C z = ((m:ℝ)*(m+1)) • z) :
    ‖⟪C^d • P.map z.val,y⟫_ℂ‖ ≤ 2*b*R^d*exp (m*|σ*log w|) := by
  have hm := (hF z hz he).trans (mul_le_of_le_one_right (by positivity) hz')
  rw [← Complex.coe_smul,inner_smul_left,norm_mul,Complex.norm_conj,
    Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hC.le _)]
  exact (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hC.le _)).trans_eq (cancel hC hR _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
