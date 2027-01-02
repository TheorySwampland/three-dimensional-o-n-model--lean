module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Color.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Channel

/-! Every rigid action on a given magnetic leg remains in its one-point colour channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension magneticExtension_spin)
open Stress.Geometry
open Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Annulus.Symmetry (Internal factor factor_append kernel_sign)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} {m i : Fin 2} {n k : ℕ}
    {x : Point 2} {y : Config 2 n} (s : System Q Δ) (h : Spectrum Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Stress.Visible.Spin (Family)
open Stress.WardFlux.Single (localCharge current)
variable {V : Family (Space (magneticExtension (normalizedKernel Q)) Δ)}
    (hm : ∀ i j, V i j ∈ Visibility.monochrome Q Δ)
    {U : Point 2 → Point 2} {w : Space (magneticExtension (normalizedKernel Q)) Δ}

include s h hm

theorem charge {l : Fin 1 → Fin 2} (hl : l 0 ≠ m) (z : Config 2 1) :
    localCharge (Flux.kernel G₀ Δ d V) (Fin.cons m l) (Flux.exterior z) U
      (Stress.WardFlux.Single.bell 4 0) = 0 := by
  have he (x : Point 2) (i j : Fin 3) := read s h (factor_cross hl) x
    (Flux.exterior z) (hm i j) d
  simp only [localCharge,current,Flux.kernel_entry,he,zero_mul,Finset.sum_const_zero,
    MeasureTheory.integral_zero]

theorem action (ha : Flux.Acts G₀ Δ d V m U w) : w ∈ Ray.channel G₀ Δ m := by
  intro l hl z hz
  rw [ha l hz]
  exact mul_eq_zero_of_right _ (charge s h hm hl z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color
end
