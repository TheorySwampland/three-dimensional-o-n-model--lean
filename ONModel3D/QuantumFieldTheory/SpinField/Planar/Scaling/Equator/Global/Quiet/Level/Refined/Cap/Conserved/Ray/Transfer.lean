module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Proportional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Color.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Orbit

/-! Transfer every rotation-invariant family of linear relations from a nonzero spin-k action of energy Δ+k to the actual complex derivative of order k on the same leg. -/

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
theorem transfer (W : Submodule ℝ (Space G₀ Δ)) (hW : W ≤ channel G₀ Δ m)
    (hR : ∀ B : Stress.Tensor, B.transpose * B = 1 → ∀ v ∈ W, spatial G₀ Δ B v ∈ W)
    (hk : 0 < k) {z : Grade.level G₀ Δ (Δ+k)} (hw : z.val ∈ W)
    (hn : z ≠ 0) (he : (A).C z = ((k:ℝ)*(k+1)) • z) :
    ∃ u ∈ W, ∃ v ∈ W, Symbol s.geometry.conformal m k u v := by
  let := Grade.finite (s.finite (Δ+k))
  obtain ⟨x,y,hx,hy,hn',h₁⟩ := Grade.peak s.geometry.conformal s.geometry.bounded W hR
    (by exact_mod_cast hk : 0 < (k:ℝ)) hw hn he
  obtain ⟨u,v,hs,h₂⟩ := symbols m k s.geometry.conformal s.geometry.bounded
  obtain ⟨hu,hv⟩ := Color.symbol s h hs
  obtain ⟨hm,hl⟩ := proportional s h W hW hx hy hn' h₁ hu hv h₂
  exact ⟨u.val,hm,v.val,hl,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
