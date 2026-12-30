module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Intersection

/-! The angle bound for each earlier fine alarm against the common projected pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart (Repeated)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Carrier.Spin (cellValue)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {f g a : (Site → A) → ℝ} {r u l s t ℓ : ℕ} {x y z : Site}
    {ν : ProbabilityMeasure Ω} {P : Sensor A 0 ℓ} {p : Letters A}
    {κ δ H U V : ℝ}

open Recovery.Layer.Band
open UniqueCFT.Report (Law)

variable {M ℓ' : ℕ} {Q : Sensor A 0 ℓ'} {q : Letters A} {κ' δ' : ℝ}
    (T : Site → Word A M → Law A)

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem Endpoints.far (h : Endpoints Q l s U f) (hx : x = 0 ∨ x = pole l) :
    ∃ j, Charged Q x s U j ∧ ∀ w, f w ≤ j w := by
  obtain ⟨g,j,hg,hj,hfj⟩ := h.old
  rcases hx with hx|hx
  · exact ⟨g,hx.symm ▸ hg,fun w => (hfj w).trans
      (mul_le_of_le_one_right (hg.read.pos w) (hj.read.unit w))⟩
  exact ⟨j,hx.symm ▸ hj,fun w => (hfj w).trans
    (mul_le_of_le_one_left (hj.read.pos w) (hg.read.unit w))⟩

theorem Endpoints.fine {κ₀ K D : ℝ} (h : Endpoints Q l s U f)
    (hν : IsFreeBoundaryState betaChi ν) (hc : Wall.Cuts ν H)
    (hp : Reported ν p P κ δ) (hq : Reported ν q Q κ' δ')
    (he : Q.read = (Tree.one P M T).output.read) (hw : width ℓ' = width ℓ*width M)
    (hk : 0 < κ₀) (hk' : κ₀ ≤ 1) (hT : ∀ i y b, κ₀ ≤ (T i y).mass b)
    (ha : Charged P z t U a) (ht : t ≤ width M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hs : Wall.Split ν (width ℓ*t) (width ℓ*Lift.reach M l z) K D) :
    expect p (Lift.along T f * a) ≤ K * expect p a * ((κ₀⁻¹)^27 * expect q f) +
      H^2 * (D * U^2) := by
  obtain ⟨x,hx,hd⟩ := Lift.far_end M h.room z
  obtain ⟨j,hj,hfj⟩ := h.far hx
  obtain ⟨r,hr,hg⟩ := hj.inner
  obtain ⟨r',hr',ha'⟩ := ha.inner
  refine (Lift.intersection T hν hc hp hq he hw hk hk' hT h.read hg hr hfj hd ha' hr'
    (ht.trans (Lift.reach_lower M l z)) hK hs).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [mul_assoc,pow_two]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ha.cost hj.cost hj.localize.cost_nonneg ha.nonneg) hD

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
