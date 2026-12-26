module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Plateau
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit

/-! First stabilize the positive change of unit, then take a joint
field limit on that subsequence. The same multiplier transports all
moments and the reconstruction. On the prescribed records it also
preserves strict negativity of each fourth cumulant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical Critical.Interaction NonGaussian Scaling Filter QFTInfra.WightmanAxiom
open Scaling.Collision (UnitFn)
open Scaling.FirstZero.Orbit (lawAt)
open Harmonic.Magnetic (mesh)

variable {ν : History.State} {z : UnitFn} {E : Set ℕ} {η : ℝ} {S : LatticeFamily}

theorem extract (hz : Calibrated ν z E) (hr : Length.Rich ν η E) (hS : IsRawField S)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw 2), StrictMono k ∧
      HasFieldLimit atTop (fun n => lawAt ν S z (v (k n))) μ ∧
      (∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W) ∧
      ((∀ᶠ n in atTop, v n ∈ E) → Strict μ) := by
  let b := base hz.free
  let q (n : ℕ) := (z (mesh (v n))).val / (b (mesh (v n))).val
  obtain ⟨c,C,hc,_,hb⟩ := hz.ratio
  obtain ⟨d,hd,l,hl,ht⟩ := (isCompact_Icc (a := c) (b := C)).tendsto_subseq
    (x := q) (fun n => hb (v n))
  have hd' := hc.trans_le hd.1
  let a := mesh ∘ (v ∘ l)
  have ha : Vanishing a := Harmonic.Magnetic.vanishing (hv.comp hl.tendsto_atTop)
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS b)
  obtain ⟨k,ρ,M,W,hk,_,hj,hlaw⟩ := (Mesh.input_of_free hz.free).arbitrary_mesh hF a ha
  have hlim : HasFieldLimit atTop (fun n => law ν S b (a (k n))) ρ := hlaw.convergence
  have hrec : Reconstructs ρ M W :=
    ⟨hlaw.moments,hlaw.os,hlaw.wick,hlaw.wightman,hlaw.centered⟩
  refine ⟨l ∘ k, ρ.map (fun ω => d • ω), hl.comp hk, ?_,
    ⟨_,_,reconstructs_smul hrec ⟨d,hd'⟩⟩, ?_⟩
  · have he : (fun n => lawAt ν S z (v ((l ∘ k) n))) =
        (fun n => (law ν S b (a (k n))).map (fun ω => q (l (k n)) • ω)) :=
      funext fun n => law_change ν hS b z (a (k n))
    rw [he]
    exact fieldLimit_map_smul hlim (ht.comp hk.tendsto_atTop)
  · intro he e he' f hf
    have hm : ∀ᶠ n in atTop, (v ∘ (l ∘ k)) n ∈ E :=
      (hl.comp hk).tendsto_atTop.eventually he
    have hs := strict hr hz.free hF hm hj hlaw
    rw [fourthCumulant_map_smul]
    exact mul_neg_of_pos_of_neg (pow_pos hd' _) (hs e he' f hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
