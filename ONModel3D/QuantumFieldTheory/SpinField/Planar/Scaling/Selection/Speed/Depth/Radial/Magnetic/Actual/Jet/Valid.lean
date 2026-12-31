module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Result

/-! Symmetry and centering of the nonlinear source before estimating its size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zeroMean zeroMean_mean)
open Update (Layers Invariant)
open Update.Power (center)
open scoped Classical

variable {A I : Type} {β : Group3 →* Equiv.Perm A} {H : Layers A} {J : Finset I}
    {u : I → Layers A}

theorem symmetric_sum (h : ∀ i ∈ J, Invariant β (u i)) :
    Invariant β (∑ i ∈ J, u i) := by
  intro r g y
  simp only [Finset.sum_apply]
  exact sum_congr rfl fun i hi => h i hi r g y

theorem symmetric_scale (h : Invariant β H) (a : ℝ) : Invariant β (a • H) := by
  intro r g y
  simp only [Pi.smul_apply,h r g y]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {k n s m : ℕ} {d D κ : ℝ}

def Valid (β : Group3 →* Equiv.Perm A) (p : Letters A) (H : Layers A) : Prop :=
  Invariant β H ∧ center p H = H

theorem Valid.sum (h : ∀ i ∈ J, Valid β p (u i)) :
    Valid β p (∑ i ∈ J, u i) :=
  ⟨symmetric_sum fun i hi => (h i hi).1,(map_sum _ _ _).trans
    (sum_congr rfl fun i hi => (h i hi).2)⟩

theorem Valid.scale (h : Valid β p H) (a : ℝ) : Valid β p (a • H) :=
  ⟨symmetric_scale h.1 a,by rw [map_smul,h.2]⟩

theorem Valid.zero : Valid β p 0 :=
  ⟨fun _ _ _ => rfl,map_zero _⟩

theorem Valid.admissible (h : Valid β p H) (hd : Decays p k d D H) :
    Admissible β p k d D H := by
  refine ⟨hd,h.1,?_⟩
  rw [← h.2]
  exact zeroMean_mean p H

theorem valid_center (p : Letters A) (hi : Invariant β H) : Valid β p (zeroMean p H) := by
  refine ⟨fun r g x => ?_,?_⟩
  · rw [zeroMean,hi,zeroMean]
  change zeroMean p (zeroMean p H) = _
  funext r x
  rw [zeroMean,zeroMean_mean,sub_zero]

theorem source_valid [Nonempty A] {q : ℕ → Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (hK : Respects β K) (Y : Field q) (F : Law A s) (j : ℕ) (hs : Symmetric β (q j))
    (h : ∀ i < n, Invariant β (layers hκ hq Y i j)) :
    Valid β (q (j+1)) (source hc hκ hq Y F n j).1 := by
  rw [source,Prod.fst_sum]
  refine Valid.sum fun d _ => ?_
  rw [term,Update.Power.extract,Prod.fst_sum]
  refine Valid.sum fun i _ => ?_
  rw [Prod.smul_fst]
  refine Valid.scale (valid_center _ ?_) _
  apply Update.Field.increment_carry
  intro N
  apply Update.potential_carry hc (positive (hq j) hκ) hK hs
  rw [curve,Prod.fst_sum]
  refine symmetric_sum fun t _ => ?_
  rw [Prod.smul_fst]
  exact symmetric_scale (h t.val t.isLt) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
