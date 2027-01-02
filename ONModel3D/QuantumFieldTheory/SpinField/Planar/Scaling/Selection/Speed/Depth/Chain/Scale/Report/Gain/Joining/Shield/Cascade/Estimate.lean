module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Comparison

/-! Order-uniform joint rarity for nested annular observations on separated balls. Both the multiplicity and the configuration are chosen after the scale threshold. -/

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

theorem estimate (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hu : u ≠ 0) (hQ : Q ∈ clusterLaws ν S u)
    (hD : 0 < D) (hε : 0 < ε) :
    ∃ T₀ ≥ (8:ℝ), ∀ T ≥ T₀, ∀ {m : ℕ} {a : Fin m → Strip T} {value : ℝ},
      Joint ν (normalizedLaw Q) a value →
      (∀ i, Rare (normalizedLaw Q) (a i) (exp (-(T^ε)))) →
      value ≤ T ^ (-(D * ((∑ i,(a i).count : ℕ) : ℝ))) := by
  obtain ⟨p,hp⟩ := exists_nat_gt ((D+1)*4)
  have hp' : 0 < p := Nat.cast_pos.mp ((by positivity : 0 < (D+1)*4).trans hp)
  obtain ⟨A,ha,hw⟩ := productControl hν Current.bounded_twist
  obtain ⟨γ,c,K,hγ,_,hc,_,hr⟩ := reverseMoment_of_twist hν Current.bounded_twist
  obtain ⟨B,hb,ht⟩ := Shell.transfers hν Current.bounded_twist (Nat.cast_nonneg p)
  obtain ⟨C,hC,hd⟩ := damping s hp'
  obtain ⟨Y,hy⟩ := eventually_atTop.mp
    (reserve (zero_le_one.trans hC) hγ hc hD hε hp (max 1 A) K)
  refine ⟨max 8 Y,le_max_left _ _,?_⟩
  intro T hT m a value w he
  obtain ⟨n,H,α₀,h⟩ := hy T ((le_max_right _ _).trans hT)
  exact w.bound s hν hS hu hQ h hw ha.le hd (zero_le_one.trans hC) hr ht hb.le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
