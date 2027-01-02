module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Support

/-! Assign the measured test to each of the specified old gates. Another point or retained private reading uses only its own distant cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite

open Critical Filter Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Survey (shell thickness district Index stop extentBox)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j J B k : ℕ}
    {K : Channel (width m) A} {p : List Signal.Mark} {S : Finset Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "w₀" => p.get i
variable (hj₀ : j ≤ J) (hJ : J ≤ 2*j) (hr : Expense.Record K g J p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)

open Density.Still (gate)

include h in
theorem within (i : Index p) : Entry.support K (Y₀ (p.get i)) ⊆ S := by
  intro z hz
  exact h (Survey.included K Y₀ p i (by
    simp only [Survey.support,mem_insert]
    exact .inr (.inr (.inr hz))))

include h in
theorem site (i : Index p) : (p.get i).1 ∈ S :=
  h (Survey.included K Y₀ p i (by simp [Survey.support]))

variable {Q : Model (↥S → A)} {Z : ℝ}
include hj₀ hr h

include hJ in
theorem assigned [Nonempty A] (hq : Condition.Rule Q K B j k Z)
    (hB : 2*Layout.budget m 1 ≤ B) (hs : S ⊆ box (Probe.size B j))
    (i : Index p) (L : Strip H₀) :
    Condition.Test Q (gate h i) ↑(district m g H₀ (p.get i) L.inner)
      (district m g H₀ (p.get i) L.outer : Set Site)ᶜ k Z := by
  refine ⟨hq.large,hq.order,hq.budget,?_,?_⟩
  · intro o
    exact sum_pos (fun a _ => mul_pos (Q.positive a) (UniqueCFT.Report.Law.positive _ o))
      univ_nonempty
  intro I J _ _ U V hu hv
  exact hq.strips (indexed hj₀ hJ hr i hB hs) (within h i) L U V (Strip.sides L hu hv)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℕ} {U : ℤ → Reference.Expansion ℕ A X} {mark : Fin 2 → A → ℝ}
    {c : Site} {x : X} {hb : Baseline U s (-(j:ℤ))}
local notation "Q₀" => TreeJet.table hb S x
local notation "M₀" => signal h mark U s j x
local notation "F₀" => Middle.leg K g mark hb S x c

theorem exterior (hne : b ≠ i) (L : Strip H₀) :
    let D := (district m g H₀ (p.get i) L.outer : Set Site)ᶜ
    Local D (M₀ b) ∧ Local D (F₀ (p.get b)) := by
  intro D
  have hw := Layout.Room.positive j
  have hm : Local D (M₀ b) := by
    refine site_local U h mark x s b D fun hy => ?_
    have hv : (g:ℝ) * ‖(p.get b).1 - (p.get b).1‖ ≤ 2*(p.get b).2.1 := by
      rw [sub_self,norm_zero,mul_zero]
      positivity
    exact Survey.distance_outside hr.base hr.positive hw (depth hj₀ hr) hr.parcel.gaps.2.2.1
      hne hv (Survey.district_mono m g H₀ (p.get i) L.right hy)
  refine ⟨hm,?_⟩
  rw [leg_at K g mark hb S x c (p.get b) (site h b) (within h b)]
  split
  · have hl : Located (gate h b) D := by
      intro y z he
      funext o
      unfold gate Entry.sample
      refine congrArg (fun v => (Meet.Erase.rows K (Y₀ (p.get b)).2
        (Y₀ (p.get b)).1 v).mass o) ?_
      funext v
      exact he _ fun hy => Survey.inputs_apart hr.base hr.positive hw (depth hj₀ hr)
        hr.parcel.gaps.2.2.1 hr.interior hne v.property
        (Survey.district_mono m g H₀ (p.get i) L.right hy)
    change Local D (Condition.predicted Q₀ (gate h) M₀ b)
    intro y z he
    simp only [Condition.predicted,report,hl y z he]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite
end
