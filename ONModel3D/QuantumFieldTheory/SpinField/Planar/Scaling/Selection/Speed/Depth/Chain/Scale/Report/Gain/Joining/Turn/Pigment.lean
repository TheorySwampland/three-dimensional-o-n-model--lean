module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ColorTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Seed

/-! A signed color combination of the stationary letters has the same strong covariance. Both the leading leg and its high-frequency remainder inherit it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Letter.Period.Magnetic.Report (colors colors_apply)
open Acceleration.Menu (Signal)
open Experiment.Price (Natural)
variable {A : Type} [Fintype A] {Δ σ : ℝ} {β : Group3 →* Equiv.Perm A}
    {s : Signal A F u Δ σ} {U : A → Mass F u} {v : Table.Map F.Tone}
    (hn : Natural s β)
    (hu : ∀ g a, Same η (Cube.action g (U (β g a))) (U a))

def Spins (η : Wide) (f : Fin 2 → Mass F u) : Prop :=
  ∀ (g : Group3) i, Same η (Cube.push g (f i)) (g.2.sign i • f (g.2.perm i))

include hn hu in
theorem pigment : Spins η (colors s.mark U) := by
  intro k i
  rw [colors_apply,colors_apply,map_sum,Finset.smul_sum]
  intro L hL hp
  rw [map_sum,map_sum]
  refine Fintype.sum_equiv (β k) _ _ fun a => ?_
  have he := hu k⁻¹ (β k a)
  rw [Cube.action,inv_inv,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at he
  have ht := hn k i (β k a)
  rw [Equiv.symm_apply_apply] at ht
  rw [map_smul,map_smul,he L hL hp,ht,mul_smul,map_smul,map_smul]

theorem Spins.scale {f : Fin 2 → Mass F u} (hf : Spins η f) (a : ℝ) :
    Spins η (fun i => a • f i) := by
  intro k i
  rw [map_smul,smul_comm (k.2.sign i) a]
  exact (hf k i).smul a

include hn hu in
theorem spins_rest (hc : Compresses η s.R v) {k : ℕ} (hk : k ≠ 0) :
    Spins η (fun i => s.R.rest s.mark k i v U) := by
  intro g i
  simp only [Letter.Period.Magnetic.Report.Replacement.rest,ite_eq_right hk,
    ContinuousLinearMap.comp_apply,Letter.Period.Magnetic.Report.Replacement.color,
    ContinuousLinearMap.proj_apply]
  refine (hc.turn g k _).trans ?_
  rw [← map_smul]
  exact hc.map k _ _ (pigment hn hu g i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
