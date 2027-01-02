module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The local dilation at a single central leg has value Δ. This fixes a nonzero transverse stress coefficient separately for each colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Eliminate.Origin.Cap.Traction (SpinTwo)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {m : Fin 2}
    {x : Config 2 2} {p : Point 2} {B : Tensor}
    {T : Family (Primary G Δ 3)} {Q : FieldLaw 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Stress.WardFlux (apart_at jac_id)
open Stress.WardFlux.Single (localAction localCharge current Killing apart_bell)
open Stress.Insertion.Radial.Mirror (values active)
variable (s : System Q Δ)
    {V : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}

include s in
theorem dilation (m : Fin 2) :
    localAction Δ (normalizedKernel Q 2 (fun _ => m)) ![0,axis 0] id 0 = Δ := by
  have hn : (0:Point 2) ≠ axis 0 := Ne.symm (by simp [axis])
  have hl : (fun _ : Fin 2 => m) = ![m,m] := by funext i;fin_cases i <;> rfl
  have hp := s.geometry.pair m m 0 (axis 0) hn
  simp only [zero_sub,interaction_radius,radius_neg,axis_length,Real.one_rpow] at hp
  have hm : normalizedKernel Q 2 (fun _ => m) ![0,axis 0] = 1 := by
    rw [hl]
    split at hp
    · exact hp
    · contradiction
  rw [localAction,hm]
  simp only [Matrix.cons_val_zero,id_eq,Pi.single_zero,map_zero,
    zero_add,jac_id,ite_true,Fin.sum_univ_three,mul_one]
  ring

theorem nonzero (ht : Selection.Network.Eliminate.Origin.Cap.Traction.Stress s V)
    (hV : SpinTwo G₀ Δ (values V)) (hΔ : 0 < Δ) (m : Fin 2) :
    profile (V 2 2).val m reference ≠ 0 := by
  intro hz
  have hn : (0:Point 2) ≠ axis 0 := Ne.symm (by simp [axis])
  have hy : Function.Injective (![0,axis 0] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hn
  obtain ⟨k,hk⟩ := (apart_at hy).exists
  have he := Stress.WardFlux.Single.LocalLaw.isolated ht.charges (fun _ => m) hy contDiff_id Killing.dilation
    (apart_bell hk 0)
  rw [dilation s m] at he
  have hh := entry_zero s.geometry.conformal s.geometry.bounded hV ht.covariant hz
  simp only [localCharge,current,hh,zero_mul,Finset.sum_const_zero,
    MeasureTheory.integral_zero] at he
  exact hΔ.ne he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
