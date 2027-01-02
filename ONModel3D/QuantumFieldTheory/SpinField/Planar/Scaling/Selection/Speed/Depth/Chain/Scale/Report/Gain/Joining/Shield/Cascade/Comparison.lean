module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Advance

/-! The prediction in the continuum bounds the one lattice mirror used by the transfer. The convergence is taken separately at each of the finitely many prefixes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Stress.Fixed Stress.Fixed.Construction
open Shell (mirror mirror_nonneg)
open Construction.Reverse (Test)
open Real (exp)

variable {ν : ProbabilityMeasure Ω} {P : FieldLaw 2}
    {T C B γ c D H α₀ η : ℝ} {a : Strip T} {p j k l m : ℕ} {X Y : Observable}
variable {A K : ℝ} {n : ℕ}
open Stress.Fixed.Gap.Compact (ProductControl)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Annulus (within band)
open Gap.Compact (productControl)

variable {Q : FieldLaw 2} {Δ ε : ℝ} {S : LatticeFamily} {u : RealTest}

theorem Realization.reflection (v : Realization ν P a)
    (hj : j < a.count) (h : Witness P (a.radius j) (history a.test j) H η) (hH : 0 < H) :
    ∀ᶠ k in atTop, mirror ν (history (v.probe k) j) (2 * v.scale k j) ≤ 2 * H := by
  obtain ⟨θ,hθ,hv⟩ := v.reflected j hj
  have hm := Real.sqrt_le_iff.mpr ⟨hH.le,h.reflect hθ⟩
  exact hv.sqrt.eventually_le_const (hm.trans_lt (by linarith only [hH] : H < 2*H))

theorem Joint.bound {a : Fin m → Strip T} {value : ℝ}
    (w : Joint ν (normalizedLaw Q) a value)
    (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hu : u ≠ 0) (hQ : Q ∈ clusterLaws ν S u)
    (h : Reserve T D η (max 1 A) B C K c γ p n H α₀)
    (hw : ProductControl ν A) (ha : 0 ≤ A)
    (hd : Damping s p C) (hc : 0 ≤ C)
    (hr : ReverseMoment ν γ c K) (ht : Shell.Transfers ν (p:ℝ) B) (hb : 0 ≤ B)
    (he : ∀ i, Rare (normalizedLaw Q) (a i) η) :
    value ≤ T ^ (-(D * ((∑ i,(a i).count : ℕ) : ℝ))) := by
  have hs (R : Spacing) : Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val) :=
    Annulus.separates hν hS hu hQ ⟨_,s.positive⟩ 0 R.property
  refine w.product h (le_max_left _ _) ha (le_max_right _ _) hw fun i => ?_
  have hi := (a i).positive
  refine (w.view i).transfer hν h hb (he i) hr ht ?_ (Nat.sub_lt hi one_pos)
  intro j hj
  have hh := hd.history hc hs h.open_gap h.damp (he i) hj
  exact (w.view i).reflection hj hh (pow_pos (pow_pos h.pos _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
