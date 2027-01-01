module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Splitting

/-! The weight identity and the movement of the two physical regions imply
sample symmetry for every test inside the central box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Carrier.Spin (turn Covariant carryWord)
open Recovery.Letter.Restart.Symmetry (digit site)
open Recovery.Layer.Band.Tree (child)
open Reading (tip)

namespace Exchange

variable {Z : Finset Site} {g : Group3}

open Translation.Placement (ancestor ancestor_child)
open Carrier.Spin (child_site site_inverse')
open Recovery.Letter.Restart.Symmetry (Space)

open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {R ℓ : ℕ} {τ δ D : ℝ} {T : Tilt (Word A m)}
    (q : Pixels.Patch A (ancestor m (k+2)) T.zone N ℓ)
    (P : Sensor A 0 ℓ) (σ₀ : SpinConfiguration 2) (h : T.Disk δ D) (ht : |τ| < δ)
    (e : Equiv.Perm ↥(T.zone \ box N))

local notation "a₀" => (Pixels.trial (Pixels.Patch.graft q P σ₀) σ₀ h ht N R k)

def Paid (T : Tilt (Word A m)) (τ : ℝ) (β : Group3 →* Equiv.Perm A)
    (g : Group3) (e : Equiv.Perm ↥(T.zone \ box N)) :=
  ∀ (z : ↥(T.zone ∪ box N)) (x : Word A m),
    (1 + T.u (reindex g e z).val (carryWord β g m x) τ).re = (1 + T.u z.val x τ).re

omit [MeasurableSingletonClass A] in
set_option maxHeartbeats 900000 in
theorem symmetry (H : Word A m → Law A) (hp : Covariant β (Carrier.reader P))
    (he : Outer q β g e) (hw : Paid T τ β g e) {S : Finset Site} (hs : S ⊆ box N) :
    (a₀).Symmetry β H g S := by
  let f : Turn (a₀).layout A :=
    ⟨(reindex g e).symm,fun _ => (digit g.1 m).symm,fun _ _ => (β g).symm⟩
  refine Sample.symmetry a₀ H f ?_ ?_ ?_
  · intro z hz
    let v := inner T.zone ⟨z,hs hz⟩
    refine ⟨reindex g e v,?_,?_,rfl,fun _ => rfl⟩
    · unfold v
      rw [move_inner]
      rfl
    change ((reindex g e).symm (reindex g e v)).val = z
    rw [Equiv.symm_apply_apply]
    rfl
  · intro w x
    obtain ⟨z,rfl⟩ := (reindex g e).surjective w
    change (1 + T.u ((reindex g e).symm (reindex g e z)).val
      ((carryWord β g m).symm x) τ).re = (1 + T.u (reindex g e z).val x τ).re
    rw [Equiv.symm_apply_apply,← hw z ((carryWord β g m).symm x),Equiv.apply_symm_apply]
  intro w d
  refine ⟨g,rfl,fun σ r v y => ?_⟩
  obtain ⟨z,rfl⟩ := (reindex g e).surjective w
  obtain ⟨i,rfl⟩ := (digit g.1 m).surjective d
  have hh := paired (R := R) q P σ₀ h ht e H hp he z i r v y σ
  simp only [f,Equiv.symm_apply_apply]
  change ((a₀).lowest H (turn g⁻¹ σ)
    (spot ((reindex g e).symm (reindex g e z)).val i r v)).mass ((β g).symm y) = _
  rw [Equiv.symm_apply_apply]
  exact hh

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
