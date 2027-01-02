module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Transfer

/-! A nonzero inversion-odd shell response in one colour forces an odd derivative order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

open Equator.Rigid (normalizedKernel)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
variable {Q : FieldLaw 2} {Δ : ℝ} {m : Fin 2} (s : System Q Δ) (h : Spectrum Q Δ)
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "A" => Grade.action s.geometry.conformal s.geometry.bounded (Δ+k)

include h in
theorem odd (hk : 0 < k) {z : Grade.level G₀ Δ (Δ+k)}
    (hc : z.val ∈ channel G₀ Δ m) (hp : z.val ∈ Color.parity Q Δ (-1))
    (hn : z ≠ 0) (he : (A).C z = ((k:ℝ)*(k+1)) • z) : Odd k := by
  let := Grade.finite (s.finite (Δ+k))
  let W := channel G₀ Δ m ⊓ Color.parity Q Δ (-1)
  have hr (B : Stress.Tensor) (hB : B.transpose * B = 1) (x : Space G₀ Δ) (hx : x ∈ W) :
      spatial G₀ Δ B x ∈ W :=
    ⟨channel_spatial s.geometry.conformal B hB _ hx.1,Color.stable_parity s _ B hB _ hx.2⟩
  obtain ⟨u,v,hu,hv,hn',h₁⟩ := Grade.peak s.geometry.conformal s.geometry.bounded W hr
    (by exact_mod_cast hk : 0 < (k:ℝ)) ⟨hc,hp⟩ hn he
  by_contra hk'
  exact hn' (zero_of_coefficient s h h₁ hu.1 hv.1
    (even_coefficient s (Nat.not_odd_iff_even.mp hk') m hu.2 hv.2)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
