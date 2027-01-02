module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Ratio

/-! Start with two direct reverse estimates. Thereafter the new mirror data for each prefix and a single shell transfer cover arbitrarily many scales. -/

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
variable {l₀ : ℝ}

theorem Realization.transfer (v : Realization ν P a)
    (hν : IsFreeBoundaryState betaChi ν)
    (h : Reserve T D η A B C K c γ p n H α₀) (hb : 0 ≤ B)
    (he : Rare P a η) (hr : ReverseMoment ν γ c K) (ht : Shell.Transfers ν (p:ℝ) B)
    (hm : ∀ j, j < a.count → ∀ᶠ k in atTop,
      mirror ν (history (v.probe k) j) (2 * v.scale k j) ≤ 2 * (α₀^4)^j)
    (hj : j < a.count) :
    ∀ᶠ k in atTop, prediction (history (v.probe k) j) (v.scale k j) ≤ α₀^(j+1) := by
  have hT := h.scale
  have hT' : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hT
  have start (u) (hu : u < a.count) : ∀ᶠ k in atTop,
      prediction (history (v.probe k) u) (v.scale k u) ≤ α₀^2 :=
    (v.initial hT hu he h.loose h.steep hr).mono fun _ hh => hh.trans h.first
  induction j with
  | zero =>
    exact (start 0 hj).mono fun _ hh =>
      hh.trans (pow_le_pow_of_le_one h.pos.le h.unit (by decide))
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      exact start 1 hj
    have hj' := Nat.lt_of_succ_lt hj
    filter_upwards [ih hj',v.gap hT hj,v.growth j hj,v.whole hT hj',hm j hj',
      (v.large j hj').eventually ht,(v.large j hj').eventually_gt_atTop 0,
      v.discard hT hj] with k hi hg hg' hw hu hs hk hd
    exact hd.trans ((ratio hν hT' hb hk hg hg' hw hu hi hs).trans (h.step hb (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
