module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Encode

/-! Recover the smeared kernel from the polynomial pairing with a fixed
point word. Only the external positions use almost-everywhere separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open Network Network.Flow Finset MeasureTheory Filter
open QFTInfra.Foundation (Config)
open Critical.Interaction (Kernel)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (mass)
open Letter.Period.Magnetic.Initial (smearing)
open Letter.Period.Magnetic.Initial.Window (density integrate)
open Mobius.Table (monic monic_append value_monic)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical

variable {n : ℕ} {b : Block} {K : Kernel 2} {δ : ℝ}

def external (K : Kernel 2) (δ : ℝ) (v : Fin n → Mark.Leg) (u : Mobius.Table) :=
  Mobius.Table.value K (u * Mark.encode δ (∏ i, Mark.token ℝ (v i)))

theorem encode_word (δ : ℝ) (v : Fin n → Mark.Leg) :
    Mark.encode δ (∏ i, Mark.token ℝ (v i)) =
      (∏ i, (v i).2.1.val^δ) • monic (fun i => (v i).2.2) (fun i => (v i).1) := by
  simp only [map_prod,Mark.encode_token,fieldAt,Finset.prod_smul,monic]

theorem reading (hK : Mobius.Table.Symmetric K)
    (v : Fin n → Mark.Leg) (hi : Function.Injective fun i => (v i).1)
    (hd : ∀ i j, (v i).1 ∉ tsupport ⇑(b.f j))
    (ht : Integrable (integrand K b (fun i => (v i).2.2) (fun i => (v i).1))) :
    Integrable (density b (external K δ v)) ∧
      integrate b (external K δ v) =
        weightedKernel (smearing K b) δ (fun i => (v i).2.2) (fun i => (v i).2.1.val)
          (fun i => (v i).1) := by
  let c := fun i => (v i).2.2
  let x := fun i => (v i).1
  let a := ∏ i, (v i).2.1.val^δ
  have hh : density b (external K δ v) =ᵐ[volume] fun y => a * integrand K b c x y := by
    filter_upwards [ae_injective_config b.n] with y hy
    by_cases hz : mass b.f y = 0
    · simp only [density,integrand,hz,mul_zero]
    have hxy : Function.Injective (Fin.append x y) :=
      Fin.append_injective_iff.mpr ⟨hi,hy,fun i j h =>
        hd i j (show x i ∈ tsupport ⇑(b.f j) from h.symm ▸ mass_support (b := b) hz j)⟩
    rw [density,external,encode_word,mul_smul_comm,mul_comm (monic b.l y),
      ← monic_append,map_smul,smul_eq_mul,value_monic hK _ hxy,mul_assoc]
    rfl
  refine ⟨(ht.const_mul a).congr hh.symm,(integral_congr_ae hh).trans ?_⟩
  rw [integral_const_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end
